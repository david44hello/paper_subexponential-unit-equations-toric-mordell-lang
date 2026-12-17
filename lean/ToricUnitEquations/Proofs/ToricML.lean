import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import ToricUnitEquations.Defs.UnitEquations
import ToricUnitEquations.Defs.ToricML
import ToricUnitEquations.Proofs.VarDropFamily
import ToricUnitEquations.Proofs.DescentSmith

/-!
# Proofs of Theorem 1.3 (Effective Subexponential Uniform Toric Mordell–Lang)
and Corollary 6.5 ($S$-Unit and Laurent-Polynomial Forms)
-/

noncomputable section

namespace ToricUnitEquations.Proofs

open ToricUnitEquations Finset

/-! ### Part 1: Torus Duality and Linear Independence of Characters on Connected Subtori -/

/-- Monomial evaluation equals character evaluation for nonnegative exponents. -/
private lemma evalMonomial_eq_evalChar {n : ℕ} (α : Fin n → ℕ) (x : ComplexTorus n) :
    evalMonomial α x = (evalChar (fun i => (α i : ℤ)) x : ℂ) := by
  simp only [evalMonomial, evalChar]
  rw [show ((∏ i : Fin n, x i ^ (α i : ℤ) : ℂˣ) : ℂ) = ∏ i : Fin n, ((x i ^ (α i : ℤ) : ℂˣ) : ℂ) from
    map_prod (Units.coeHom ℂ) _ _]
  apply Finset.prod_congr rfl
  intro i _
  simp [Units.val_zpow_eq_zpow_val]

/-- Multiplicativity of `evalMonomial`: `(g * h)^α = g^α * h^α`. -/
private lemma evalMonomial_mul {n : ℕ} (α : Fin n → ℕ) (g h : ComplexTorus n) :
    evalMonomial α (g * h) = evalMonomial α g * evalMonomial α h := by
  simp only [evalMonomial, Pi.mul_apply, Units.val_mul, mul_pow, Finset.prod_mul_distrib]

/-- Multiplicativity of `evalChar` in the exponent. -/
private lemma evalChar_add {n : ℕ} (β₁ β₂ : Fin n → ℤ) (x : ComplexTorus n) :
    evalChar (β₁ + β₂) x = evalChar β₁ x * evalChar β₂ x := by
  simp only [evalChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

private lemma evalChar_sub {n : ℕ} (β₁ β₂ : Fin n → ℤ) (x : ComplexTorus n) :
    evalChar (β₁ - β₂) x = evalChar β₁ x / evalChar β₂ x := by
  simp only [evalChar, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

/-- **Torus Duality Core:** For any connected algebraic subtorus `H` (`H.lattice ≤ ℤ^n` saturated),
a character `β : Fin n → ℤ` vanishes identically on `H.toSubgroup` iff `β ∈ H.lattice`.
Proved unconditionally via Mathlib's `Module.free_of_finite_type_torsion_free'` on `ℤ^n / H.lattice`
and the real positive test point `h_j = 2^{φ(e_j)}`. -/
lemma evalChar_eq_one_on_subtorus_iff {n : ℕ} (H : ConnectedSubtorus n) (β : Fin n → ℤ) :
    (∀ h ∈ H.toSubgroup, evalChar β h = 1) ↔ β ∈ H.lattice := by
  constructor
  · intro hvan
    by_contra hnot
    let Lsub : Submodule ℤ (Fin n → ℤ) := H.lattice.toIntSubmodule
    let Q := (Fin n → ℤ) ⧸ Lsub
    haveI : Module.Finite ℤ Q := Module.Finite.of_surjective Lsub.mkQ (Submodule.mkQ_surjective _)
    haveI : Module.IsTorsionFree ℤ Q := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro k q hkx
      rcases eq_or_ne k 0 with rfl | hk
      · exact Or.inl rfl
      · right
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change (Submodule.Quotient.mk (k • x) : Q) = 0 at hkx
          rw [Submodule.Quotient.mk_eq_zero] at hkx
          change (Submodule.Quotient.mk x : Q) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact H.saturated k x hk hkx
    haveI : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ Q
    have hq_ne : (Lsub.mkQ β : Q) ≠ 0 := by
      intro h0
      have h1 : β ∈ Lsub := (Submodule.Quotient.mk_eq_zero Lsub).mp h0
      exact hnot h1
    obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (Lsub.mkQ β) idx ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq_ne
      apply b.repr.injective
      ext idx
      simpa using hall idx
    let φ : (Fin n → ℤ) →+ ℤ :=
      ((Finsupp.lapply idx).comp (b.repr.toLinearMap.comp Lsub.mkQ)).toAddMonoidHom
    have hφ_ker : ∀ γ ∈ H.lattice, φ γ = 0 := by
      intro γ hγ
      have hmk : Lsub.mkQ γ = 0 := (Submodule.Quotient.mk_eq_zero Lsub).mpr hγ
      change b.repr (Lsub.mkQ γ) idx = 0
      rw [hmk, map_zero, Finsupp.zero_apply]
    have hφ_β : φ β ≠ 0 := hidx
    let twoU : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    let h : ComplexTorus n := fun j => twoU ^ (φ (Pi.single j 1))
    have hzpow_sum : ∀ (s : Finset (Fin n)) (e : Fin n → ℤ),
        twoU ^ (∑ j ∈ s, e j) = ∏ j ∈ s, twoU ^ (e j) := by
      intro s e
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]
    have heval : ∀ γ : Fin n → ℤ, evalChar γ h = twoU ^ (φ γ) := by
      intro γ
      have hγ_eq : γ = ∑ j : Fin n, γ j • Pi.single j (1 : ℤ) := by
        ext i
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have hφ_sum : φ γ = ∑ j : Fin n, γ j * φ (Pi.single j 1) := by
        conv_lhs => rw [hγ_eq]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
      rw [hφ_sum, hzpow_sum]
      simp only [evalChar, h]
      apply Finset.prod_congr rfl
      intro j _
      rw [← zpow_mul, mul_comm]
    have hh_mem : h ∈ H.toSubgroup := by
      intro γ hγ
      rw [heval γ, hφ_ker γ hγ, zpow_zero]
    have h1 := hvan h hh_mem
    rw [heval β] at h1
    have h1C : ((2 : ℂ) ^ (φ β)) = 1 := by
      have := congrArg Units.val h1
      simpa [twoU, Units.val_zpow_eq_zpow_val] using this
    have h1R : ((2 : ℝ) ^ (φ β)) = 1 := by
      have : (((2 : ℝ) ^ (φ β) : ℝ) : ℂ) = (1 : ℂ) := by
        simpa using h1C
      exact Complex.ofReal_injective this
    have hpow_ne : (2 : ℝ) ^ (φ β) ≠ 1 := by
      rcases lt_or_gt_of_ne hφ_β with hneg | hpos
      · have hlt : (2 : ℝ) ^ (φ β) < (2 : ℝ) ^ (0 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num) hneg
        rw [zpow_zero] at hlt
        exact ne_of_lt hlt
      · have hgt : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (φ β) :=
          zpow_lt_zpow_right₀ (by norm_num) hpos
        rw [zpow_zero] at hgt
        exact ne_of_gt hgt
    exact hpow_ne h1R
  · intro hβ h hh
    exact hh β hβ

/-- If `H.toSubgroup ≤ monomialKernel R`, then `H.toSubgroup ≤ (satClosure R).toSubgroup`! -/
lemma subtorus_le_satClosure_of_le_monomialKernel {n : ℕ}
    (H : ConnectedSubtorus n) (R : Set (Fin n → ℤ))
    (hsub : H.toSubgroup ≤ monomialKernel R) :
    H.toSubgroup ≤ (satClosure R).toSubgroup := by
  have hR_in : R ⊆ (H.lattice : Set (Fin n → ℤ)) := by
    intro β hβ
    change β ∈ H.lattice
    rw [← evalChar_eq_one_on_subtorus_iff]
    intro h hh
    exact hsub hh β hβ
  have hclos : AddSubgroup.closure R ≤ H.lattice := (AddSubgroup.closure_le H.lattice).mpr hR_in
  intro h hh β hβ
  obtain ⟨k, hk, hkβ⟩ := hβ
  exact hh β (H.saturated k β hk (hclos hkβ))

/-! ### Part 2: Strong `$K$-Basis Descent` (Preserving Sub-Sum Vanishing on Character Classes) -/

/-- Strong `$K$-basis descent` over any finite exponent set `Box : Finset ι` and subfield `K ⊂ ℂ`:
given `s` polynomials `f_j` over `ℂ` supported on `Box`, produces `Q ≤ s * Box.card` polynomials
`g_q` over `K` supported on `Box` such that:
1. `∀ y, (∀ q, ∑ g_q y^α = 0) → (∀ j, ∑ f_j y^α = 0)`,
2. for EVERY subset `C ⊆ Box` and EVERY `K`-valued tuple `v : ι → K`,
   `(∀ q, ∑_{α ∈ C} g_q α * v α = 0) ↔ (∀ j, ∑_{α ∈ C} f_j α * (v α : ℂ) = 0)`! -/
lemma kBasisDescent_strong {ι : Type*} [DecidableEq ι]
    (K : Subfield ℂ) (Box : Finset ι) {s : ℕ} (f : Fin s → ι → ℂ) :
    ∃ (Q : ℕ) (g : Fin Q → ι → K),
      Q ≤ s * Box.card ∧
      (∀ (w : ι → ℂ),
        (∀ q : Fin Q, ∑ α ∈ Box, (g q α : ℂ) * w α = 0) →
        (∀ j : Fin s, ∑ α ∈ Box, f j α * w α = 0)) ∧
      (∀ (C : Finset ι), C ⊆ Box → ∀ (v : ι → K),
        (∀ q : Fin Q, ∑ α ∈ C, g q α * v α = 0) ↔
        (∀ j : Fin s, ∑ α ∈ C, f j α * (v α : ℂ) = 0)) := by
  classical
  have hsingle : ∀ j : Fin s,
      ∃ (t : ℕ) (e : Fin t → ℂ) (a : Fin t → ι → K),
        t ≤ Box.card ∧
        LinearIndependent K e ∧
        (∀ α ∈ Box, f j α = ∑ u : Fin t, (a u α : ℂ) * e u) := by
    intro j
    let V : Submodule K ℂ := Submodule.span K (Box.image (f j) : Set ℂ)
    haveI : Module.Finite K V := Module.Finite.span_of_finite K (Finset.finite_toSet _)
    let t := Module.finrank K V
    have ht_le : t ≤ Box.card := by
      have h1 := finrank_span_le_card (R := K) (Box.image (f j) : Set ℂ)
      have h2 : (Box.image (f j) : Set ℂ).toFinset = Box.image (f j) := by
        ext z; exact Set.mem_toFinset.trans Finset.mem_coe
      rw [h2] at h1
      exact le_trans h1 Finset.card_image_le
    let b : Module.Basis (Fin t) K V := Module.finBasis K V
    let e : Fin t → ℂ := fun u => (b u : ℂ)
    have he_li : LinearIndependent K e := by
      have h1 := b.linearIndependent
      exact h1.map' V.subtype (Submodule.ker_subtype V)
    let a : Fin t → ι → K := fun u α =>
      if hα : α ∈ Box then
        b.repr ⟨f j α, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hα))⟩ u
      else 0
    refine ⟨t, e, a, ht_le, he_li, ?_⟩
    intro α hα
    have hsum := b.sum_repr ⟨f j α, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hα))⟩
    have hval := congrArg Subtype.val hsum
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    rw [← hval]
    apply Finset.sum_congr rfl
    intro u _
    simp only [a, dif_pos hα, e]
    rfl
  let t : Fin s → ℕ := fun j => (hsingle j).choose
  let e : (j : Fin s) → Fin (t j) → ℂ := fun j => (hsingle j).choose_spec.choose
  let a : (j : Fin s) → Fin (t j) → ι → K := fun j => (hsingle j).choose_spec.choose_spec.choose
  have hspec : ∀ j : Fin s,
      t j ≤ Box.card ∧ LinearIndependent K (e j) ∧
      (∀ α ∈ Box, f j α = ∑ u : Fin (t j), (a j u α : ℂ) * e j u) :=
    fun j => (hsingle j).choose_spec.choose_spec.choose_spec
  let idxType := (j : Fin s) × Fin (t j)
  let Q : ℕ := Fintype.card idxType
  let equivQ : Fin Q ≃ idxType := (Fintype.equivFin idxType).symm
  let g : Fin Q → ι → K := fun q => a (equivQ q).1 (equivQ q).2
  have hQ_le : Q ≤ s * Box.card := by
    calc Q = ∑ j : Fin s, t j := by simp [Q, idxType]
      _ ≤ ∑ _j : Fin s, Box.card := Finset.sum_le_sum (fun j _ => (hspec j).1)
      _ = s * Box.card := by simp
  refine ⟨Q, g, hQ_le, ?_, ?_⟩
  · intro w hgw j
    have h1 : ∀ α ∈ Box, f j α * w α = ∑ u : Fin (t j), e j u * ((a j u α : ℂ) * w α) := by
      intro α hα
      rw [(hspec j).2.2 α hα, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    rw [← Finset.mul_sum]
    have hq0 : ∑ α ∈ Box, (a j u α : ℂ) * w α = 0 := by
      have h := hgw (equivQ.symm ⟨j, u⟩)
      have heq : g (equivQ.symm ⟨j, u⟩) = a j u := by
        dsimp only [g]
        rw [Equiv.apply_symm_apply]
      rwa [heq] at h
    rw [hq0, mul_zero]
  · intro C hC v
    constructor
    · intro hgv j
      have h1 : ∀ α ∈ C, f j α * (v α : ℂ) = ∑ u : Fin (t j), e j u * ((a j u α * v α : K) : ℂ) := by
        intro α hα
        rw [(hspec j).2.2 α (hC hα), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro u _
      rw [← Finset.mul_sum]
      have hq0 : ∑ α ∈ C, a j u α * v α = 0 := by
        have h := hgv (equivQ.symm ⟨j, u⟩)
        have heq : g (equivQ.symm ⟨j, u⟩) = a j u := by
          dsimp only [g]
          rw [Equiv.apply_symm_apply]
        rwa [heq] at h
      have : (∑ α ∈ C, ((a j u α * v α : K) : ℂ)) = ((∑ α ∈ C, a j u α * v α : K) : ℂ) := by
        push_cast; rfl
      rw [this, hq0, ZeroMemClass.coe_zero, mul_zero]
    · intro hfv q
      set j := (equivQ q).1
      set u := (equivQ q).2
      have hfj := hfv j
      have h1 : ∀ α ∈ C, f j α * (v α : ℂ) = ∑ u' : Fin (t j), ((a j u' α * v α : K) : ℂ) * e j u' := by
        intro α hα
        rw [(hspec j).2.2 α (hC hα), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u' _; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm] at hfj
      have hlin : ∑ u' : Fin (t j), (∑ α ∈ C, a j u' α * v α) • e j u' = 0 := by
        have hterm : ∀ u' : Fin (t j),
            (∑ α ∈ C, a j u' α * v α) • e j u' =
            ∑ α ∈ C, ((a j u' α * v α : K) : ℂ) * e j u' := by
          intro u'
          change ((∑ α ∈ C, a j u' α * v α : K) : ℂ) * e j u' = _
          rw [← Finset.sum_mul]
          push_cast; rfl
        simp_rw [hterm]
        exact hfj
      have hzero := (Fintype.linearIndependent_iff.mp (hspec j).2.1)
        (fun u' => ∑ α ∈ C, a j u' α * v α) hlin
      exact hzero u

/-! ### Part 3: Minimal Vanishing Block Partitions -/

/-- Given any finite set `S` and nonzero terms `t : ι → K` (`∀ α ∈ S, t α ≠ 0`) with
`∑_{α ∈ S} t α = 0`, `S` partitions into pairwise disjoint minimal vanishing blocks `B`
(`|B| ≥ 2`, `∑_{α ∈ B} t α = 0`, no proper nonempty vanishing subblock). -/
lemma exists_minimal_vanishing_partition {ι K : Type*} [DecidableEq ι] [Field K]
    (S : Finset ι) (t : ι → K) (ht_ne : ∀ α ∈ S, t α ≠ 0) (hsum : ∑ α ∈ S, t α = 0) :
    ∃ P : Finset (Finset ι),
      P.biUnion id = S ∧
      (∀ B ∈ P, 2 ≤ B.card ∧ ∑ α ∈ B, t α = 0 ∧
        ∀ J : Finset ι, J ⊂ B → J.Nonempty → ∑ α ∈ J, t α ≠ 0) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) := by
  classical
  -- Strong induction on S.card
  suffices hgen : ∀ (k : ℕ) (S : Finset ι), S.card = k →
      (∀ α ∈ S, t α ≠ 0) → ∑ α ∈ S, t α = 0 →
      ∃ P : Finset (Finset ι),
        P.biUnion id = S ∧
        (∀ B ∈ P, 2 ≤ B.card ∧ ∑ α ∈ B, t α = 0 ∧
          ∀ J : Finset ι, J ⊂ B → J.Nonempty → ∑ α ∈ J, t α ≠ 0) ∧
        (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) from
    hgen S.card S rfl ht_ne hsum
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih S hScard ht_ne hsum
  by_cases hSe : S = ∅
  · subst hSe
    exact ⟨∅, by simp, by simp, by simp⟩
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    let good : Finset (Finset ι) := S.powerset.filter (fun B => B.Nonempty ∧ ∑ α ∈ B, t α = 0)
    have hgood_ne : good.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hSne, hsum⟩⟩
    obtain ⟨B, hBgood, hBmin⟩ := Finset.exists_min_image good Finset.card hgood_ne
    simp only [good, Finset.mem_filter, Finset.mem_powerset] at hBgood
    obtain ⟨hBsub, hBne, hBsum⟩ := hBgood
    have hB2 : 2 ≤ B.card := by
      by_contra hlt
      have h1 : B.card = 1 := by have := Finset.card_pos.mpr hBne; omega
      obtain ⟨α, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.sum_singleton] at hBsum
      exact ht_ne α (hBsub (Finset.mem_singleton_self α)) hBsum
    have hBmin_prop : ∀ J : Finset ι, J ⊂ B → J.Nonempty → ∑ α ∈ J, t α ≠ 0 := by
      intro J hJB hJne hJsum
      have hJg : J ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.trans hJB.le hBsub), hJne, hJsum⟩
      have := hBmin J hJg
      have := Finset.card_lt_card hJB
      omega
    -- Recurse on S \ B
    have hrest_card : (S \ B).card < k := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card hBsub
      omega
    have hrest_sum : ∑ α ∈ S \ B, t α = 0 := by
      have := Finset.sum_sdiff hBsub (f := t)
      rw [hBsum, hsum, add_zero] at this
      exact this
    obtain ⟨P', hP'u, hP'b, hP'd⟩ := ih (S \ B).card hrest_card (S \ B) rfl
      (fun α hα => ht_ne α (Finset.sdiff_subset hα)) hrest_sum
    have hB_notin : B ∉ P' := by
      intro hBin
      obtain ⟨α, hαB⟩ := hBne
      have hαu : α ∈ P'.biUnion id := Finset.mem_biUnion.mpr ⟨B, hBin, hαB⟩
      rw [hP'u] at hαu
      exact (Finset.mem_sdiff.mp hαu).2 hαB
    refine ⟨insert B P', ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert, id_eq, hP'u, Finset.union_sdiff_of_subset hBsub]
    · intro B' hB'
      rw [Finset.mem_insert] at hB'
      rcases hB' with rfl | hB'P
      · exact ⟨hB2, hBsum, hBmin_prop⟩
      · exact hP'b B' hB'P
    · intro B₁ hB₁ B₂ hB₂ hne
      rw [Finset.mem_insert] at hB₁ hB₂
      rcases hB₁ with h1eq | h₁ <;> rcases hB₂ with h2eq | h₂
      · exact absurd (h1eq.trans h2eq.symm) hne
      · subst h1eq
        rw [Finset.disjoint_left]
        intro α hαB hαB₂
        have hαu : α ∈ S \ B₁ := hP'u ▸ Finset.mem_biUnion.mpr ⟨B₂, h₂, hαB₂⟩
        exact (Finset.mem_sdiff.mp hαu).2 hαB
      · subst h2eq
        rw [Finset.disjoint_right]
        intro α hαB hαB₁
        have hαu : α ∈ S \ B₂ := hP'u ▸ Finset.mem_biUnion.mpr ⟨B₁, h₁, hαB₁⟩
        exact (Finset.mem_sdiff.mp hαu).2 hαB
      · exact hP'd B₁ h₁ B₂ h₂ hne

/-- Upper bound on the number of partitions of a finset `S` of size `≤ M`:
every partition of `S` into pairwise disjoint nonempty blocks is determined by a map `S → Fin S.card`
(assigning each element to the index of its block), so at most `M ^ M` partitions exist! -/
lemma card_partitions_le {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    ((S.powerset.powerset.filter (fun P =>
      P.biUnion id = S ∧ (∀ B ∈ P, B.Nonempty) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂))).card : ℕ) ≤ S.card ^ S.card := by
  classical
  let parts := S.powerset.powerset.filter (fun P =>
    P.biUnion id = S ∧ (∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂))
  by_cases hS : S = ∅
  · subst hS
    have hsub : parts ⊆ {∅} := by
      intro P hP
      simp only [parts, Finset.mem_filter, Finset.mem_powerset] at hP
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨B, hBP⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨x, hxB⟩ := hP.2.2.1 B hBP
      have : x ∈ (∅ : Finset ι) := hP.2.1 ▸ Finset.mem_biUnion.mpr ⟨B, hBP, hxB⟩
      exact Finset.notMem_empty x this
    calc parts.card ≤ ({∅} : Finset (Finset (Finset ι))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = 0 ^ 0 := rfl
  · -- Map each partition P to the function f_P : S → S sending x to min-element (via arbitrary linear equiv) of its block!
    -- Even simpler: map P to f_P : S → S picking a canonical representative `rep B ∈ B` for each block `B ∈ P`!
    -- Two partitions with the same map `f_P : S → S` have identical fibers `B = {x ∈ S | f_P x = rep B}`, so `P₁ = P₂`!
    let rep : Finset ι → ι := fun B =>
      if h : B.Nonempty then h.choose else (Finset.nonempty_iff_ne_empty.mpr hS).choose
    have hrep_mem : ∀ B : Finset ι, B.Nonempty → rep B ∈ B := by
      intro B hB; simp only [rep, dif_pos hB]; exact hB.choose_spec
    let toMap : Finset (Finset ι) → (S → S) := fun P x =>
      if h : ∃ B ∈ P, x.1 ∈ B then
        if hPu : P.biUnion id = S then
          ⟨rep h.choose, by
            have hm : rep h.choose ∈ P.biUnion id :=
              Finset.mem_biUnion.mpr ⟨h.choose, h.choose_spec.1, hrep_mem h.choose ⟨x.1, h.choose_spec.2⟩⟩
            rwa [hPu] at hm⟩
        else x
      else x
    have hinj : Set.InjOn toMap (parts : Set (Finset (Finset ι))) := by
      intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_coe, parts, Finset.mem_filter] at hP₁ hP₂
      obtain ⟨_, hU₁, hne₁, hdisj₁⟩ := hP₁
      obtain ⟨_, hU₂, hne₂, hdisj₂⟩ := hP₂
      have hval : ∀ (P : Finset (Finset ι)),
          P.biUnion id = S → (∀ B ∈ P, B.Nonempty) →
          (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) →
          ∀ B ∈ P, ∀ (x : S), x.1 ∈ B → (toMap P x).1 = rep B := by
        intro P hU _ hdisj B hBP x hxB
        have hex : ∃ B' ∈ P, x.1 ∈ B' := ⟨B, hBP, hxB⟩
        simp only [toMap, dif_pos hex, dif_pos hU]
        have hBeq : hex.choose = B := by
          by_contra hneB
          exact Finset.disjoint_left.mp (hdisj _ hex.choose_spec.1 _ hBP hneB) hex.choose_spec.2 hxB
        rw [hBeq]
      -- Hence two elements x, y ∈ S lie in the same block of P iff toMap P x = toMap P y!
      have hsame : ∀ (P : Finset (Finset ι)),
          P.biUnion id = S → (∀ B ∈ P, B.Nonempty) →
          (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) →
          ∀ B ∈ P, B = S.filter (fun y => ∃ hy : y ∈ S, (toMap P ⟨y, hy⟩).1 = rep B) := by
        intro P hU hneP hdisj B hBP
        ext y
        simp only [Finset.mem_filter]
        constructor
        · intro hyB
          have hyS : y ∈ S := hU ▸ Finset.mem_biUnion.mpr ⟨B, hBP, hyB⟩
          exact ⟨hyS, hyS, hval P hU hneP hdisj B hBP ⟨y, hyS⟩ hyB⟩
        · rintro ⟨hyS, _, hyrep⟩
          have hyu : y ∈ P.biUnion id := hU.symm ▸ hyS
          rw [Finset.mem_biUnion] at hyu
          obtain ⟨B', hB'P, hyB'⟩ := hyu
          have h1 := hval P hU hneP hdisj B' hB'P ⟨y, hyS⟩ hyB'
          have hrep_eq : rep B' = rep B := h1.symm.trans hyrep
          have hmemB : rep B' ∈ B := hrep_eq ▸ hrep_mem B (hneP B hBP)
          have hmemB' : rep B' ∈ B' := hrep_mem B' (hneP B' hB'P)
          have hBeq : B' = B := by
            by_contra hneB
            exact Finset.disjoint_left.mp (hdisj B' hB'P B hBP hneB) hmemB' hmemB
          exact hBeq ▸ hyB'
      -- Show P₁ ⊆ P₂ and P₂ ⊆ P₁
      ext B
      constructor
      · intro hBP₁
        obtain ⟨x, hxB⟩ := hne₁ B hBP₁
        have hxS : x ∈ S := hU₁ ▸ Finset.mem_biUnion.mpr ⟨B, hBP₁, hxB⟩
        have hxu₂ : x ∈ P₂.biUnion id := hU₂.symm ▸ hxS
        rw [Finset.mem_biUnion] at hxu₂
        obtain ⟨B₂, hB₂P₂, hxB₂⟩ := hxu₂
        have hrep_eq : rep B = rep B₂ := by
          have h1 := hval P₁ hU₁ hne₁ hdisj₁ B hBP₁ ⟨x, hxS⟩ hxB
          have h2 := hval P₂ hU₂ hne₂ hdisj₂ B₂ hB₂P₂ ⟨x, hxS⟩ hxB₂
          have h3 := congrArg (fun f : S → S => (f ⟨x, hxS⟩).1) heq
          exact h1.symm.trans (h3.trans h2)
        have hBeq : B = B₂ := by
          rw [hsame P₁ hU₁ hne₁ hdisj₁ B hBP₁, hsame P₂ hU₂ hne₂ hdisj₂ B₂ hB₂P₂]
          ext y
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hyS
          have h3 := congrArg (fun f : S → S => (f ⟨y, hyS⟩).1) heq
          constructor
          · rintro ⟨_, h⟩; exact ⟨hyS, h3.symm.trans (h.trans hrep_eq)⟩
          · rintro ⟨_, h⟩; exact ⟨hyS, h3.trans (h.trans hrep_eq.symm)⟩
        exact hBeq ▸ hB₂P₂
      · intro hBP₂
        obtain ⟨x, hxB⟩ := hne₂ B hBP₂
        have hxS : x ∈ S := hU₂ ▸ Finset.mem_biUnion.mpr ⟨B, hBP₂, hxB⟩
        have hxu₁ : x ∈ P₁.biUnion id := hU₁.symm ▸ hxS
        rw [Finset.mem_biUnion] at hxu₁
        obtain ⟨B₁, hB₁P₁, hxB₁⟩ := hxu₁
        have hrep_eq : rep B₁ = rep B := by
          have h1 := hval P₁ hU₁ hne₁ hdisj₁ B₁ hB₁P₁ ⟨x, hxS⟩ hxB₁
          have h2 := hval P₂ hU₂ hne₂ hdisj₂ B hBP₂ ⟨x, hxS⟩ hxB
          have h3 := congrArg (fun f : S → S => (f ⟨x, hxS⟩).1) heq
          exact h1.symm.trans (h3.trans h2)
        have hBeq : B = B₁ := by
          rw [hsame P₂ hU₂ hne₂ hdisj₂ B hBP₂, hsame P₁ hU₁ hne₁ hdisj₁ B₁ hB₁P₁]
          ext y
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hyS
          have h3 := congrArg (fun f : S → S => (f ⟨y, hyS⟩).1) heq
          constructor
          · rintro ⟨_, h⟩; exact ⟨hyS, h3.trans (h.trans hrep_eq.symm)⟩
          · rintro ⟨_, h⟩; exact ⟨hyS, h3.symm.trans (h.trans hrep_eq)⟩
        exact hBeq ▸ hB₁P₁
    calc parts.card
        = (parts.image toMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (S → S) := Finset.card_le_univ _
      _ = S.card ^ S.card := by simp

/-- Every point `y ∈ X` lies in a maximal connected-subtorus translate `y · H₀ ⊆ X`
(chosen by minimizing `Module.finrank ℤ H.lattice.toIntSubmodule`). -/
private lemma exists_maximal_translate {n : ℕ} (X : Set (ComplexTorus n))
    (y : ComplexTorus n) (hy : y ∈ X) :
    ∃ H₀ : ConnectedSubtorus n, IsMaximalTranslate X y H₀ := by
  classical
  let P_rank (k : ℕ) : Prop :=
    ∃ H : ConnectedSubtorus n, subtorusTranslate y H ⊆ X ∧
      Module.finrank ℤ H.lattice.toIntSubmodule = k
  have hex_k : ∃ k, P_rank k := by
    let Htriv : ConnectedSubtorus n := ⟨⊤, fun _ _ _ _ => trivial⟩
    have htriv : subtorusTranslate y Htriv ⊆ X := by
      rintro z ⟨h, hh, rfl⟩
      have hh1 : h = 1 := by
        ext j
        have := hh (Pi.single j 1) trivial
        simpa [evalChar, Pi.single_apply] using this
      simpa [hh1] using hy
    exact ⟨Module.finrank ℤ Htriv.lattice.toIntSubmodule, Htriv, htriv, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨H₀, hH₀sub, hH₀rank⟩ := Nat.find_spec hex_k
  refine ⟨H₀, hH₀sub, ?_⟩
  intro g' H' hH'sub hinc
  have hy_in : y ∈ subtorusTranslate g' H' := hinc ⟨1, Subgroup.one_mem _, (mul_one y).symm⟩
  obtain ⟨h', hh', hy_eq⟩ := hy_in
  have hg'_eq : subtorusTranslate g' H' = subtorusTranslate y H' := by
    ext z
    simp only [subtorusTranslate, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨h'⁻¹ * u, Subgroup.mul_mem _ (Subgroup.inv_mem _ hh') hu,
        by rw [hy_eq, mul_assoc, mul_inv_cancel_left]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨h' * u, Subgroup.mul_mem _ hh' hu, by rw [hy_eq, mul_assoc]⟩
  have hH₀_le_H' : H₀.toSubgroup ≤ H'.toSubgroup := by
    intro h hh
    have hyh : y * h ∈ subtorusTranslate y H' := hg'_eq ▸ hinc ⟨h, hh, rfl⟩
    obtain ⟨u, hu, heq⟩ := hyh
    exact (mul_left_cancel heq) ▸ hu
  have hlat_le : H'.lattice ≤ H₀.lattice := by
    intro β hβ
    rw [← evalChar_eq_one_on_subtorus_iff]
    intro h hh
    exact hH₀_le_H' hh β hβ
  have hrank_ge : k₀ ≤ Module.finrank ℤ H'.lattice.toIntSubmodule :=
    Nat.find_min' hex_k ⟨H', hg'_eq ▸ hH'sub, rfl⟩
  have hlat_eq : H'.lattice = H₀.lattice := by
    apply le_antisymm hlat_le
    intro β hβ
    haveI : Module.Finite ℤ H₀.lattice.toIntSubmodule :=
      Module.Finite.of_injective H₀.lattice.toIntSubmodule.subtype Subtype.val_injective
    haveI : Module.Free ℤ H₀.lattice.toIntSubmodule := Module.free_of_finite_type_torsion_free'
    haveI : Module.Finite ℤ H'.lattice.toIntSubmodule :=
      Module.Finite.of_injective H'.lattice.toIntSubmodule.subtype Subtype.val_injective
    haveI : Module.Free ℤ H'.lattice.toIntSubmodule := Module.free_of_finite_type_torsion_free'
    let subM : Submodule ℤ H₀.lattice.toIntSubmodule :=
      H'.lattice.toIntSubmodule.comap H₀.lattice.toIntSubmodule.subtype
    haveI : Module.Finite ℤ subM := Module.Finite.of_injective subM.subtype Subtype.val_injective
    haveI : Module.Free ℤ subM := Module.free_of_finite_type_torsion_free'
    have hsubM_rank : Module.finrank ℤ subM = Module.finrank ℤ H₀.lattice.toIntSubmodule := by
      have heq_sub : Module.finrank ℤ subM = Module.finrank ℤ H'.lattice.toIntSubmodule := by
        have e : subM ≃ₗ[ℤ] H'.lattice.toIntSubmodule :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hlat_le x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      have hle := Submodule.finrank_le subM
      rw [heq_sub] at hle ⊢
      omega
    have htor : ∃ k : ℤ, k ≠ 0 ∧ k • β ∈ H'.lattice := by
      let b : Module.Basis (Fin (Module.finrank ℤ subM)) ℤ subM := Module.finBasis ℤ subM
      by_contra hnone
      push Not at hnone
      let b' : Fin (Module.finrank ℤ subM) → H₀.lattice.toIntSubmodule := fun i => (b i).1
      have hli : LinearIndependent ℤ (Fin.cons (⟨β, hβ⟩ : H₀.lattice.toIntSubmodule) b') := by
        rw [Fintype.linearIndependent_iff]
        intro c hsum
        rw [Fin.sum_univ_succ] at hsum
        simp only [Fin.cons_zero, Fin.cons_succ] at hsum
        have hc0 : c 0 = 0 := by
          by_contra hc0
          have hmem : c 0 • (⟨β, hβ⟩ : H₀.lattice.toIntSubmodule) ∈ subM := by
            have heq : c 0 • (⟨β, hβ⟩ : H₀.lattice.toIntSubmodule) = -(∑ i, c i.succ • (b i).1) :=
              eq_neg_of_add_eq_zero_left hsum
            rw [heq]
            apply Submodule.neg_mem
            apply Submodule.sum_mem
            intro i _
            exact Submodule.smul_mem _ _ (b i).2
          exact hnone (c 0) hc0 hmem
        have hsum_b : ∑ i, c i.succ • b i = 0 := by
          apply Subtype.ext
          simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
          simpa [hc0, b'] using hsum
        have hcsucc := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => c i.succ) hsum_b
        intro idx
        refine Fin.cases hc0 hcsucc idx
      have hle := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨k, hk, hkβ⟩ := htor
    exact H'.saturated k β hk hkβ
  have hH_eq : H' = H₀ := by
    cases H'; cases H₀; congr
  rw [hg'_eq, hH_eq]

/-! ### Part 4: Core Profile-Counting Engine (Shared by Theorem 1.3 and Corollary 6.5(2)) -/

/-- General toric Mordell–Lang covering & maximality engine over ANY finite exponent box
`Box : Finset (Fin n → ℤ)` (`|Box| = M`, with `s ≤ M` complex equations and Smith index
bound `S_idx ≥ 1`). Proves:
- Existence of `L ≤ max 1 (S_idx * M^{M^3} * C̃) * exp(ε r)` maximal connected-subtorus translates
  `g_ℓ H_ℓ ⊆ X` with `g_ℓ ∈ (a · Γ) ∩ X`,
- Pairwise distinct translates `subtorusTranslate (g ℓ₁) (H ℓ₁) ≠ subtorusTranslate (g ℓ₂) (H ℓ₂)`,
- Complete coverage `(a · Γ) ∩ X = ⋃_ℓ ((a · Γ) ∩ g_ℓ H_ℓ)`,
- EVERY maximal translate `g₀ H₀ ⊆ X` meeting `a · Γ` appears verbatim in the list! -/
private theorem toric_ml_core_box
    {n : ℕ} (hn : 1 ≤ n)
    (hMT1 : ∀ m, 1 ≤ m → UnitEquationBound m)
    (Box : Finset (Fin n → ℤ)) (M_bound : ℕ) (hBox_le : Box.card ≤ M_bound) (hM_pos : 1 ≤ M_bound)
    (S_idx : ℝ) (hSidx : 1 ≤ S_idx)
    (hSmith_box : ∀ R : Finset (Fin n → ℤ),
      (∀ v ∈ R, ∃ α ∈ Box, ∃ β ∈ Box, v = α - β) →
      ∃ cosetReps : Finset (ComplexTorus n),
        (cosetReps.card : ℝ) ≤ S_idx ∧
        (∀ x ∈ monomialKernel (R : Set (Fin n → ℤ)),
          ∃ c ∈ cosetReps, x ∈ subtorusTranslate c (satClosure (R : Set (Fin n → ℤ)))))
    (d : ℕ) (hd : 1 ≤ d) (ε : ℚ) (hε : 0 < ε) :
    ∃ C_core : ℝ, 1 ≤ C_core ∧
      ∀ (K : Subfield ℂ) [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin n → Kˣ) (s : ℕ) (f : Fin s → (Fin n → ℤ) → ℂ),
            s ≤ M_bound →
            let X : Set (ComplexTorus n) :=
              {y | ∀ j : Fin s, ∑ α ∈ Box, f j α * (evalChar α y : ℂ) = 0}
            ∃ (L : ℕ) (g : Fin L → ComplexTorus n) (H : Fin L → ConnectedSubtorus n),
              (∀ ℓ, g ℓ ∈ embeddedCoset K Γ a ∩ X) ∧
              (∀ ℓ, subtorusTranslate (g ℓ) (H ℓ) ⊆ X) ∧
              (embeddedCoset K Γ a ∩ X =
                ⋃ ℓ : Fin L, (embeddedCoset K Γ a ∩ subtorusTranslate (g ℓ) (H ℓ))) ∧
              (∀ (g₀ : ComplexTorus n) (H₀ : ConnectedSubtorus n),
                IsMaximalTranslate X g₀ H₀ →
                (embeddedCoset K Γ a ∩ subtorusTranslate g₀ H₀).Nonempty →
                ∃ ℓ : Fin L, subtorusTranslate (g ℓ) (H ℓ) = subtorusTranslate g₀ H₀) ∧
              (∀ ℓ, IsMaximalTranslate X (g ℓ) (H ℓ)) ∧
              (∀ ℓ₁ ℓ₂, subtorusTranslate (g ℓ₁) (H ℓ₁) = subtorusTranslate (g ℓ₂) (H ℓ₂) →
                ℓ₁ = ℓ₂) ∧
              ((L : ℝ) ≤ C_core * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) := by
  classical
  -- Pre-compute uniform constant C_core independent of K, Γ, a, s, f!
  let Tmax : ℕ := max 1 (M_bound ^ 3)
  have hTmax_pos : 1 ≤ Tmax := le_max_left _ _
  have hC_eq_ex : ∀ (m T : ℕ), 1 ≤ m → 1 ≤ T →
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
          ∀ (Γ : Subgroup (Fin m → Kˣ)), FiniteMultRank Γ →
            ∀ (a : Fin m → Kˣ),
              (unitSolSet Γ a).Finite ∧
              ((unitSolSet Γ a).ncard : ℝ) ≤
                C * Real.exp (((ε / (T : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
    fun m T hm hT => hMT1 m hm d hd (ε / (T : ℚ)) (div_pos hε (Nat.cast_pos.mpr hT))
  let C_pair : ℕ → ℕ → ℝ := fun m T =>
    if h : 1 ≤ m ∧ 1 ≤ T then (hC_eq_ex m T h.1 h.2).choose else 1
  have hC_pair_ge : ∀ m T, 1 ≤ C_pair m T := by
    intro m T; simp only [C_pair]; split_ifs with h
    · exact (hC_eq_ex m T h.1 h.2).choose_spec.1
    · exact le_rfl
  let pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 (max 1 M_bound)) ×ˢ (Finset.Icc 1 Tmax)
  have h11_mem : (1, 1) ∈ pairs :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 M_bound⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, hTmax_pos⟩⟩
  have hpairs_ne : pairs.Nonempty := ⟨(1, 1), h11_mem⟩
  let C_max1 : ℝ := pairs.sup' hpairs_ne (fun p => C_pair p.1 p.2)
  have hCmax1_ge : 1 ≤ C_max1 :=
    le_trans (hC_pair_ge 1 1) (Finset.le_sup' (f := fun p : ℕ × ℕ => C_pair p.1 p.2) h11_mem)
  let C_tilde : ℝ := C_max1 ^ Tmax
  let C_core : ℝ := max 1 (S_idx * ((M_bound : ℝ) ^ (M_bound ^ 3)) * C_tilde)
  refine ⟨C_core, le_max_left _ _, ?_⟩
  intro K _ hKd Γ hΓ a s f hs X
  -- Case 0: (a · Γ) ∩ X = ∅ -> L = 0!
  by_cases hInt_ne : (embeddedCoset K Γ a ∩ X).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hInt_ne
    refine ⟨0, Fin.elim0, Fin.elim0, fun ℓ => Fin.elim0 ℓ, fun ℓ => Fin.elim0 ℓ, ?_, ?_,
      fun ℓ => Fin.elim0 ℓ, fun ℓ => Fin.elim0 ℓ, ?_⟩
    · simp [hInt_ne]
    · intro g₀ H₀ hmax hne
      exfalso
      obtain ⟨y, hyc, hyH⟩ := hne
      have : y ∈ embeddedCoset K Γ a ∩ X := ⟨hyc, hmax.1 hyH⟩
      rw [hInt_ne] at this; exact this
    · simp only [Nat.cast_zero]
      exact mul_nonneg (by linarith [le_max_left (1 : ℝ) (S_idx * ((M_bound : ℝ) ^ (M_bound ^ 3)) * C_tilde)])
        (le_of_lt (Real.exp_pos _))
  -- Apply strong K-basis descent to f on Box!
  obtain ⟨Q, gK, hQ_le, hXK_sub, hXK_iff⟩ := kBasisDescent_strong K Box f
  have hQ_bound : Q ≤ M_bound ^ 2 :=
    calc Q ≤ s * Box.card := hQ_le
      _ ≤ M_bound * M_bound := Nat.mul_le_mul hs hBox_le
      _ = M_bound ^ 2 := (sq M_bound).symm
  -- Helper: evaluate K-character on (Fin n → Kˣ)
  let evalCharK : (Fin n → ℤ) → (Fin n → Kˣ) → Kˣ := fun α x => ∏ i : Fin n, (x i) ^ (α i)
  have hevalCharK_coe : ∀ (α : Fin n → ℤ) (x : Fin n → Kˣ),
      ((evalCharK α x : K) : ℂ) = (evalChar α (embedTorus K x) : ℂ) := by
    intro α x
    have h1 : ((evalCharK α x : K) : ℂ) =
        ∏ i : Fin n, (((x i) ^ (α i) : Kˣ) : ℂ) := by
      simp only [evalCharK]
      rw [show ((∏ i : Fin n, x i ^ α i : Kˣ) : K) = ∏ i : Fin n, ((x i ^ α i : Kˣ) : K) from
        map_prod (Units.coeHom K) _ _]
      push_cast
      rfl
    have h2 : (evalChar α (embedTorus K x) : ℂ) =
        ∏ i : Fin n, (((embedTorus K x i) ^ (α i) : ℂˣ) : ℂ) := by
      simp only [evalChar]
      exact map_prod (Units.coeHom ℂ) _ _
    rw [h1, h2]
    apply Finset.prod_congr rfl
    intro i _
    simp [embedTorus, Units.val_zpow_eq_zpow_val]
    exact map_zpow₀ K.subtype (x i : K) (α i)
  -- Support S_q of gK q inside Box
  let Sq : Fin Q → Finset (Fin n → ℤ) := fun q => Box.filter (fun α => gK q α ≠ 0)
  -- Case 1: All gK q vanish identically on Box (so X = Set.univ!).
  by_cases hall0 : ∀ q : Fin Q, Sq q = ∅
  · have hXuniv : X = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
      apply hXK_sub
      intro q
      apply Finset.sum_eq_zero
      intro α hα
      have h0 : gK q α = 0 := by
        by_contra hne
        have : α ∈ Sq q := Finset.mem_filter.mpr ⟨hα, hne⟩
        rw [hall0 q] at this
        exact Finset.notMem_empty α this
      simp [h0]
    obtain ⟨g₀, hg₀c, hg₀X⟩ := hInt_ne
    let Hfull : ConnectedSubtorus n :=
      ⟨⊥, fun k β hk h => by
        simp only [AddSubgroup.mem_bot] at h ⊢
        ext i; have := congrFun h i
        simp only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
        exact this.resolve_left hk⟩
    have hHfull_tr : subtorusTranslate g₀ Hfull = Set.univ := by
      ext y
      simp only [subtorusTranslate, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      refine ⟨g₀⁻¹ * y, ?_, by simp⟩
      intro β hβ
      simp only [Hfull, AddSubgroup.mem_bot] at hβ
      subst hβ; simp [evalChar]
    have hmax_full : IsMaximalTranslate X g₀ Hfull := by
      refine ⟨by rw [hXuniv]; exact Set.subset_univ _, ?_⟩
      intro g' H' _ hsub
      rw [hHfull_tr] at hsub ⊢
      exact Set.eq_univ_of_univ_subset hsub
    refine ⟨1, fun _ => g₀, fun _ => Hfull, fun _ => ⟨hg₀c, hg₀X⟩, fun _ => hmax_full.1, ?_, ?_,
      fun _ => hmax_full, fun ℓ₁ ℓ₂ _ => Subsingleton.elim ℓ₁ ℓ₂, ?_⟩
    · ext y; simp [hHfull_tr, hXuniv]
    · intro g' H' hmax' _
      refine ⟨0, ?_⟩
      have := hmax'.2 g₀ Hfull hmax_full.1 (by rw [hHfull_tr]; exact Set.subset_univ _)
      exact this
    · simp only [Nat.cast_one]
      have hC1 : 1 ≤ C_core := le_max_left _ _
      have hexp1 : 1 ≤ Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
        rw [Real.one_le_exp_iff]; positivity
      nlinarith
  -- Case 2: Some Sq q is nonempty (hence M_bound ≥ 2 since every nonempty Sq q has ≥ 2 terms!).
  -- Keep only the nonzero equations q ∈ Q_nz := {q : Fin Q | (Sq q).Nonempty}.
  let Qnz : Finset (Fin Q) := Finset.univ.filter (fun q => (Sq q).Nonempty)
  have hQnz_ne : Qnz.Nonempty := by
    obtain ⟨q, hq⟩ := not_forall.mp hall0
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, Finset.nonempty_iff_ne_empty.mpr hq⟩⟩
  -- Define the finite set of valid minimal vanishing profiles P : (q : Qnz) → Finset (Finset (Fin n → ℤ))
  let validPart (q : Qnz) : Finset (Finset (Finset (Fin n → ℤ))) :=
    (Sq q.1).powerset.powerset.filter (fun P =>
      P.biUnion id = Sq q.1 ∧ (∀ B ∈ P, 2 ≤ B.card) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂))
  let Profiles : Finset ((q : Qnz) → Finset (Finset (Fin n → ℤ))) :=
    Fintype.piFinset validPart
  -- Bound Profiles.card ≤ M_bound ^ (M_bound ^ 3)
  have hProfiles_card : (Profiles.card : ℝ) ≤ (M_bound : ℝ) ^ (M_bound ^ 3) := by
    have hnat : Profiles.card ≤ M_bound ^ (M_bound ^ 3) := by
      rw [Fintype.card_piFinset]
      have h1 : ∀ q : Qnz, (validPart q).card ≤ M_bound ^ M_bound := by
        intro q
        have hsub : validPart q ⊆ (Sq q.1).powerset.powerset.filter (fun P =>
            P.biUnion id = Sq q.1 ∧ (∀ B ∈ P, B.Nonempty) ∧
            (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)) := by
          intro P hP
          simp only [validPart, Finset.mem_filter] at hP ⊢
          exact ⟨hP.1, hP.2.1, fun B hB => Finset.card_pos.mp (by have := hP.2.2.1 B hB; omega), hP.2.2.2⟩
        have hSq_le : (Sq q.1).card ≤ M_bound := le_trans (Finset.card_filter_le _ _) hBox_le
        calc (validPart q).card
            ≤ (Sq q.1).card ^ (Sq q.1).card := le_trans (Finset.card_le_card hsub) (card_partitions_le (Sq q.1))
          _ ≤ M_bound ^ (Sq q.1).card := Nat.pow_le_pow_left hSq_le _
          _ ≤ M_bound ^ M_bound := Nat.pow_le_pow_right hM_pos hSq_le
      calc ∏ q : Qnz, (validPart q).card
          ≤ ∏ _q : Qnz, (M_bound ^ M_bound) := Finset.prod_le_prod' (fun q _ => h1 q)
        _ = (M_bound ^ M_bound) ^ Qnz.card := by simp
        _ = M_bound ^ (M_bound * Qnz.card) := by rw [← pow_mul]
        _ ≤ M_bound ^ (M_bound ^ 3) := by
            apply Nat.pow_le_pow_right hM_pos
            have hQnz_le : Qnz.card ≤ M_bound ^ 2 :=
              le_trans (le_trans (Finset.card_le_univ Qnz) (by simp [Fintype.card_fin])) hQ_bound
            calc M_bound * Qnz.card ≤ M_bound * M_bound ^ 2 := Nat.mul_le_mul_left _ hQnz_le
              _ = M_bound ^ 3 := by ring
    exact_mod_cast hnat
  -- For each profile P ∈ Profiles, define its relation set R(P) ⊂ ℤ^n, its block set Blks(P),
  -- and its finite set of realized translates!
  -- To pick α₀(q, B) ∈ B deterministically, use Classical.choose on B.Nonempty.
  let blkPivot (B : Finset (Fin n → ℤ)) : Fin n → ℤ :=
    if h : B.Nonempty then h.choose else 0
  have hblkPivot_mem : ∀ B : Finset (Fin n → ℤ), B.Nonempty → blkPivot B ∈ B := by
    intro B hB; simp only [blkPivot, dif_pos hB]; exact hB.choose_spec
  let relSet (P : (q : Qnz) → Finset (Finset (Fin n → ℤ))) : Finset (Fin n → ℤ) :=
    Finset.univ.biUnion (fun q : Qnz =>
      (P q).biUnion (fun B =>
        (B.erase (blkPivot B)).image (fun α => α - blkPivot B)))
  let subtorusOf (P : (q : Qnz) → Finset (Finset (Fin n → ℤ))) : ConnectedSubtorus n :=
    satClosure (relSet P : Set (Fin n → ℤ))
  -- A point x ∈ Γ (representing y = embedTorus K (a * x)) realizes profile P if for every q and B ∈ P q,
  -- ∑_{α ∈ B} gK q α * (a * x)^α = 0 with no proper nonempty vanishing subblock!
  let Realizes (P : (q : Qnz) → Finset (Finset (Fin n → ℤ))) (x : Fin n → Kˣ) : Prop :=
    x ∈ Γ ∧ ∀ (q : Qnz), ∀ B ∈ P q,
      (∑ α ∈ B, gK q.1 α * (evalCharK α (a * x) : K) = 0) ∧
      (∀ J : Finset (Fin n → ℤ), J ⊂ B → J.Nonempty →
        ∑ α ∈ J, gK q.1 α * (evalCharK α (a * x) : K) ≠ 0)
  -- KEY LEMMA A: If x realizes P ∈ Profiles, then for ANY y ∈ (embedTorus K (a * x)) · (monomialKernel (relSet P)),
  -- we have y ∈ X!
  have hreal_in_X : ∀ P ∈ Profiles, ∀ x : Fin n → Kˣ, Realizes P x →
      ∀ z ∈ monomialKernel (relSet P : Set (Fin n → ℤ)),
        embedTorus K (a * x) * z ∈ X := by
    intro P hP x hRx z hz
    simp only [X, Set.mem_ofPred_eq]
    apply hXK_sub
    intro q
    by_cases hqnz : (Sq q).Nonempty
    · let q' : Qnz := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqnz⟩⟩
      have hPq := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP) q')).2
      have hsum_Sq : ∑ α ∈ Box, (gK q α : ℂ) * (evalChar α (embedTorus K (a * x) * z) : ℂ) =
          ∑ α ∈ Sq q, (gK q α : ℂ) * (evalChar α (embedTorus K (a * x) * z) : ℂ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro α hα hnot
        simp only [Sq, Finset.mem_filter, not_and, not_not] at hnot
        simp [hnot hα]
      rw [hsum_Sq, ← hPq.1]
      rw [Finset.sum_biUnion (t := id) (fun B₁ h₁ B₂ h₂ hne => hPq.2.2 B₁ h₁ B₂ h₂ hne)]
      apply Finset.sum_eq_zero
      intro B hB
      have hBne : B.Nonempty := Finset.card_pos.mp (by have := hPq.2.1 B hB; omega)
      set α₀ := blkPivot B
      have hscale : ∀ α ∈ B, (evalChar α z : ℂ) = (evalChar α₀ z : ℂ) := by
        intro α hα
        by_cases hEq : α = α₀
        · rw [hEq]
        · have hrel_mem : α - α₀ ∈ relSet P := by
            simp only [relSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨q', B, hB, α, Finset.mem_erase.mpr ⟨hEq, hα⟩, rfl⟩
          have hz1 : evalChar (α - α₀) z = 1 := hz (α - α₀) hrel_mem
          rw [evalChar_sub, div_eq_one] at hz1
          exact congrArg Units.val hz1
      have hterm : ∀ α ∈ B,
          (gK q α : ℂ) * (evalChar α (embedTorus K (a * x) * z) : ℂ) =
          (evalChar α₀ z : ℂ) * ((gK q α * (evalCharK α (a * x) : K) : K) : ℂ) := by
        intro α hα
        have hmul : evalChar α (embedTorus K (a * x) * z) =
            evalChar α (embedTorus K (a * x)) * evalChar α z := by
          simp [evalChar, mul_zpow, Finset.prod_mul_distrib]
        rw [hmul, Units.val_mul, hscale α hα, ← hevalCharK_coe α (a * x)]
        push_cast; ring
      dsimp only [id_eq]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsumB := (hRx.2 q' B hB).1
      have hcoe : ∑ α ∈ B, ((gK q α * (evalCharK α (a * x) : K) : K) : ℂ) =
          ((∑ α ∈ B, gK q α * (evalCharK α (a * x) : K) : K) : ℂ) := by
        push_cast; rfl
      rw [hcoe, hsumB, ZeroMemClass.coe_zero, mul_zero]
    · apply Finset.sum_eq_zero
      intro α hα
      have h0 : gK q α = 0 := by
        by_contra hne
        exact hqnz ⟨α, Finset.mem_filter.mpr ⟨hα, hne⟩⟩
      simp [h0]
  -- KEY LEMMA B: For each P ∈ Profiles, count the number of realized cosets of `subtorusOf P`!
  -- Specifically, show there is a finite list of translates (g, subtorusOf P) of cardinality
  -- ≤ S_idx * C_tilde * exp(ε * multRank Γ) covering every x with Realizes P x AND every translate
  -- `(embedTorus K (a * x)) · (subtorusOf P)` for every x with Realizes P x!
  have hprofile_translates : ∀ P ∈ Profiles,
      ∃ (Ts : Finset (ComplexTorus n)),
        (Ts.card : ℝ) ≤ S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) ∧
        (∀ g ∈ Ts, g ∈ embeddedCoset K Γ a ∩ X ∧ subtorusTranslate g (subtorusOf P) ⊆ X) ∧
        (∀ x : Fin n → Kˣ, Realizes P x →
          ∃ g ∈ Ts, subtorusTranslate (embedTorus K (a * x)) (subtorusOf P) =
            subtorusTranslate g (subtorusOf P)) := by
    intro P hP
    -- For each block (q, B), collect the ratio map φ_{q,B}(x) = ((a*x)^{α - α₀})_{α ∈ B \ {α₀}}
    let BlkIdx := (q : Qnz) × {B // B ∈ P q}
    let T_P : ℕ := Fintype.card BlkIdx
    have hTP_pos : 1 ≤ T_P := by
      obtain ⟨q₀, hq₀⟩ := hQnz_ne
      have hPq₀ := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP) ⟨q₀, hq₀⟩)).2
      have hne : (P ⟨q₀, hq₀⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h1 : Sq q₀ = ∅ := by rw [← hPq₀.1, hemp]; simp
        exact (Finset.mem_filter.mp hq₀).2.ne_empty h1
      obtain ⟨B₀, hB₀⟩ := hne
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨q₀, hq₀⟩, ⟨B₀, hB₀⟩⟩⟩
    have hTP_le : T_P ≤ Tmax := by
      have h1 : T_P ≤ M_bound ^ 3 := by
        calc T_P = ∑ q : Qnz, (P q).card := by simp [T_P, BlkIdx]
          _ ≤ ∑ _q : Qnz, M_bound := by
              apply Finset.sum_le_sum
              intro q _
              have hPq := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP) q)).2
              have hle_Sq : (P q).card ≤ (Sq q.1).card := by
                have hcard_eq : (Sq q.1).card = ∑ B ∈ P q, B.card := by
                  rw [← hPq.1]
                  rw [Finset.card_biUnion (t := id) (fun B₁ h₁ B₂ h₂ hne => hPq.2.2 B₁ h₁ B₂ h₂ hne)]
                  rfl
                have hge : (P q).card ≤ ∑ B ∈ P q, B.card := by
                  calc (P q).card = ∑ _B ∈ P q, 1 := by simp
                    _ ≤ ∑ B ∈ P q, B.card := Finset.sum_le_sum (fun B hB => by have := hPq.2.1 B hB; omega)
                omega
              exact le_trans hle_Sq (le_trans (Finset.card_filter_le _ _) hBox_le)
          _ = Qnz.card * M_bound := by simp
          _ ≤ M_bound ^ 2 * M_bound := Nat.mul_le_mul_right _
              (le_trans (le_trans (Finset.card_le_univ Qnz) (by simp [Fintype.card_fin])) hQ_bound)
          _ = M_bound ^ 3 := by ring
      exact le_trans h1 (le_max_right _ _)
    -- Shared canonical enumeration of B \ {blkPivot B} for each block idx : BlkIdx
    let blkEquiv (idx : BlkIdx) : Fin (idx.2.1.card - 1) ≃ (idx.2.1.erase (blkPivot idx.2.1)) :=
      (Fintype.equivFinOfCardEq (by
        have hPq := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP) idx.1)).2
        have hBne : idx.2.1.Nonempty := Finset.card_pos.mp (by have := hPq.2.1 idx.2.1 idx.2.2; omega)
        simp [Finset.card_erase_of_mem (hblkPivot_mem idx.2.1 hBne)])).symm
    let blkRatioSet (idx : BlkIdx) : Set (Fin (idx.2.1.card - 1) → Kˣ) :=
      {ρ | ∃ x : Fin n → Kˣ, Realizes P x ∧ ∀ k, ρ k = evalCharK ((blkEquiv idx k).1 - blkPivot idx.2.1) (a * x)}
    have hblk_bound : ∀ idx : BlkIdx,
        (blkRatioSet idx).Finite ∧
        ((blkRatioSet idx).ncard : ℝ) ≤
          C_max1 * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
      intro idx
      set q := idx.1
      set B := idx.2.1
      set hB := idx.2.2
      have hPq := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP) q)).2
      have hB2 : 2 ≤ B.card := hPq.2.1 B hB
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      set α₀ := blkPivot B
      have hα₀B : α₀ ∈ B := hblkPivot_mem B hBne
      let B' := B.erase α₀
      let eB : Fin (B.card - 1) ≃ B' := blkEquiv idx
      let m := B.card - 1
      have hm1 : 1 ≤ m := by omega
      have hmM : m ≤ max 1 M_bound := by
        have hBsub : B ⊆ Sq q.1 := by
          intro α hα; rw [← hPq.1]; exact Finset.mem_biUnion.mpr ⟨B, hB, hα⟩
        have hBle : B.card ≤ M_bound := le_trans (Finset.card_le_card hBsub) (le_trans (Finset.card_filter_le _ _) hBox_le)
        exact le_trans (by omega : m ≤ M_bound) (le_max_right _ _)
      let φB : (Fin n → Kˣ) →* (Fin m → Kˣ) :=
        { toFun := fun x k => evalCharK ((eB k).1 - α₀) x
          map_one' := by ext k; simp [evalCharK]
          map_mul' := fun x y => by ext k; simp [evalCharK, mul_zpow, Finset.prod_mul_distrib] }
      let ΓB : Subgroup (Fin m → Kˣ) := Γ.map φB
      obtain ⟨hΓB_fin, hΓB_rank⟩ := multRank_subgroup_map_le Γ hΓ φB
      have hgK_ne : ∀ α ∈ B, gK q.1 α ≠ 0 := by
        intro α hα
        have hmem : α ∈ Sq q.1 := by rw [← hPq.1]; exact Finset.mem_biUnion.mpr ⟨B, hB, hα⟩
        exact (Finset.mem_filter.mp hmem).2
      let gU : (α : Fin n → ℤ) → α ∈ B → Kˣ := fun α hα => Units.mk0 (gK q.1 α) (hgK_ne α hα)
      let aB : Fin m → Kˣ := fun k =>
        -(gU (eB k).1 (Finset.mem_of_mem_erase (eB k).2) / gU α₀ hα₀B) * φB a k
      have hmaps : ∀ ρ ∈ blkRatioSet idx, (φB a)⁻¹ * ρ ∈ unitSolSet ΓB aB := by
        rintro ρ ⟨x, hRx, hρeq⟩
        have hρ_eq : ρ = φB (a * x) := funext hρeq
        have hinv : (φB a)⁻¹ * ρ = φB x := by rw [hρ_eq, map_mul, inv_mul_cancel_left]
        refine ⟨hinv ▸ Subgroup.mem_map_of_mem φB hRx.1, ?_, ?_⟩
        · change ∑ k : Fin m, (aB k : K) * (((φB a)⁻¹ * ρ) k : K) = 1
          have hterm : ∀ k : Fin m,
              (aB k : K) * (((φB a)⁻¹ * ρ) k : K) =
              -(gK q.1 (eB k).1 * (evalCharK (eB k).1 (a * x) : K)) /
                (gK q.1 α₀ * (evalCharK α₀ (a * x) : K)) := by
            intro k
            rw [hinv]
            have h1 : (φB a k : K) * (φB x k : K) = (evalCharK ((eB k).1 - α₀) (a * x) : K) := by
              rw [← Units.val_mul, ← Pi.mul_apply, ← map_mul]
              rfl
            have h2 : (evalCharK ((eB k).1 - α₀) (a * x) : K) =
                (evalCharK (eB k).1 (a * x) : K) / (evalCharK α₀ (a * x) : K) := by
              have hu : evalCharK ((eB k).1 - α₀) (a * x) =
                  evalCharK (eB k).1 (a * x) / evalCharK α₀ (a * x) := by
                simp only [evalCharK, Pi.sub_apply, zpow_sub, div_eq_mul_inv,
                  Finset.prod_mul_distrib, Finset.prod_inv_distrib]
              rw [hu, Units.val_div_eq_div_val]
            have h3 : (aB k : K) * (φB x k : K) =
                -(gK q.1 (eB k).1 / gK q.1 α₀) * ((φB a k : K) * (φB x k : K)) := by
              simp only [aB, gU, Units.val_mul, Units.val_neg, Units.val_div_eq_div_val, Units.val_mk0]
              ring
            rw [h3, h1, h2]
            have h4 : gK q.1 α₀ ≠ 0 := hgK_ne α₀ hα₀B
            have h5 : (evalCharK α₀ (a * x) : K) ≠ 0 := Units.ne_zero _
            field_simp
          simp_rw [hterm]
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
          have hbij : ∑ k : Fin m, gK q.1 (eB k).1 * (evalCharK (eB k).1 (a * x) : K) =
              ∑ α ∈ B', gK q.1 α * (evalCharK α (a * x) : K) := by
            rw [← Finset.sum_attach B' (fun α => gK q.1 α * (evalCharK α (a * x) : K))]
            exact Fintype.sum_equiv eB _ _ (fun _ => rfl)
          rw [hbij]
          have hadd := Finset.add_sum_erase B (fun α => gK q.1 α * (evalCharK α (a * x) : K)) hα₀B
          rw [(hRx.2 q B hB).1] at hadd
          have hneg : -(∑ α ∈ B', gK q.1 α * (evalCharK α (a * x) : K)) =
              gK q.1 α₀ * (evalCharK α₀ (a * x) : K) := by linear_combination -hadd
          rw [hneg]
          exact div_self (mul_ne_zero (hgK_ne α₀ hα₀B) (Units.ne_zero _))
        · intro J hJne hJnu hJ0
          have hterm : ∀ k : Fin m,
              (aB k : K) * (((φB a)⁻¹ * ρ) k : K) =
              -(gK q.1 (eB k).1 * (evalCharK (eB k).1 (a * x) : K)) /
                (gK q.1 α₀ * (evalCharK α₀ (a * x) : K)) := by
            intro k
            rw [hinv]
            have h1 : (φB a k : K) * (φB x k : K) = (evalCharK ((eB k).1 - α₀) (a * x) : K) := by
              rw [← Units.val_mul, ← Pi.mul_apply, ← map_mul]; rfl
            have h2 : (evalCharK ((eB k).1 - α₀) (a * x) : K) =
                (evalCharK (eB k).1 (a * x) : K) / (evalCharK α₀ (a * x) : K) := by
              have hu : evalCharK ((eB k).1 - α₀) (a * x) =
                  evalCharK (eB k).1 (a * x) / evalCharK α₀ (a * x) := by
                simp only [evalCharK, Pi.sub_apply, zpow_sub, div_eq_mul_inv,
                  Finset.prod_mul_distrib, Finset.prod_inv_distrib]
              rw [hu, Units.val_div_eq_div_val]
            have h3 : (aB k : K) * (φB x k : K) =
                -(gK q.1 (eB k).1 / gK q.1 α₀) * ((φB a k : K) * (φB x k : K)) := by
              simp only [aB, gU, Units.val_mul, Units.val_neg, Units.val_div_eq_div_val, Units.val_mk0]
              ring
            rw [h3, h1, h2]
            have h4 : gK q.1 α₀ ≠ 0 := hgK_ne α₀ hα₀B
            have h5 : (evalCharK α₀ (a * x) : K) ≠ 0 := Units.ne_zero _
            field_simp
          simp_rw [hterm] at hJ0
          rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div, neg_eq_zero, div_eq_zero_iff] at hJ0
          rcases hJ0 with hnum | hden
          · let Jsub : Finset (Fin n → ℤ) := J.image (fun k => (eB k).1)
            have hJsub_ne : Jsub.Nonempty := hJne.image _
            have hJsub_ss : Jsub ⊂ B := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun α hα => by
                rw [Finset.mem_image] at hα; obtain ⟨k, _, rfl⟩ := hα
                exact Finset.mem_of_mem_erase (eB k).2, fun heq => by
                have hα₀m : α₀ ∈ Jsub := heq ▸ hα₀B
                rw [Finset.mem_image] at hα₀m; obtain ⟨k, _, hk⟩ := hα₀m
                exact Finset.ne_of_mem_erase (eB k).2 hk⟩
            apply (hRx.2 q B hB).2 Jsub hJsub_ss hJsub_ne
            rw [Finset.sum_image (fun k₁ _ k₂ _ h => eB.injective (Subtype.ext h))]
            exact hnum
          · exact absurd hden (mul_ne_zero (hgK_ne α₀ hα₀B) (Units.ne_zero _))
      obtain ⟨hfinB, hcardB⟩ := (hC_eq_ex m T_P hm1 hTP_pos).choose_spec.2 K hKd ΓB hΓB_fin aB
      have hfinR : (blkRatioSet idx).Finite :=
        Set.Finite.of_finite_image (hfinB.subset (by rintro _ ⟨ρ, hρ, rfl⟩; exact hmaps ρ hρ))
          (mul_right_injective _).injOn
      have hcardR : (blkRatioSet idx).ncard ≤ (unitSolSet ΓB aB).ncard := by
        calc (blkRatioSet idx).ncard
            = ((fun ρ => (φB a)⁻¹ * ρ) '' blkRatioSet idx).ncard :=
              (Set.ncard_image_of_injective _ (mul_right_injective _)).symm
          _ ≤ (unitSolSet ΓB aB).ncard :=
              Set.ncard_le_ncard (by rintro _ ⟨ρ, hρ, rfl⟩; exact hmaps ρ hρ) hfinB
      have hpair_mem : (m, T_P) ∈ pairs :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmM⟩, Finset.mem_Icc.mpr ⟨hTP_pos, hTP_le⟩⟩
      have hCpair_le : C_pair m T_P ≤ C_max1 :=
        Finset.le_sup' (f := fun p : ℕ × ℕ => C_pair p.1 p.2) hpair_mem
      have hCeq_eq : (hC_eq_ex m T_P hm1 hTP_pos).choose = C_pair m T_P := by
        simp [C_pair, hm1, hTP_pos]
      have hexp_le : Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank ΓB : ℝ)) ≤
          Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hεT : (0 : ℝ) ≤ ((ε / (T_P : ℚ) : ℚ) : ℝ) := by
          exact_mod_cast (le_of_lt (div_pos hε (Nat.cast_pos.mpr hTP_pos)))
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hΓB_rank) hεT
      have hC0 : 0 ≤ C_pair m T_P := by linarith [hC_pair_ge m T_P]
      refine ⟨hfinR, ?_⟩
      calc ((blkRatioSet idx).ncard : ℝ)
          ≤ ((unitSolSet ΓB aB).ncard : ℝ) := by exact_mod_cast hcardR
        _ ≤ C_pair m T_P * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank ΓB : ℝ)) := hCeq_eq ▸ hcardB
        _ ≤ C_pair m T_P * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le hC0
        _ ≤ C_max1 * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
            mul_le_mul_of_nonneg_right hCpair_le (le_of_lt (Real.exp_pos _))
    -- Combine the T_P finite block ratio sets into a finite product LambdaFin!
    let LambdaFin : Finset ((idx : BlkIdx) → Fin (idx.2.1.card - 1) → Kˣ) :=
      Fintype.piFinset (fun idx => (hblk_bound idx).1.toFinset)
    have hLambda_card : (LambdaFin.card : ℝ) ≤ C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      have hterm : ∀ idx : BlkIdx,
          (((hblk_bound idx).1.toFinset.card : ℕ) : ℝ) ≤
            C_max1 * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
        intro idx
        rw [← Set.ncard_eq_toFinset_card _ (hblk_bound idx).1]
        exact (hblk_bound idx).2
      have hprod_le : ∀ s : Finset BlkIdx,
          ∏ idx ∈ s, (((hblk_bound idx).1.toFinset.card : ℕ) : ℝ) ≤
          ∏ _idx ∈ s, (C_max1 * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ))) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s hb ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hterm b) ih (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
            (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
      calc ∏ idx : BlkIdx, (((hblk_bound idx).1.toFinset.card : ℕ) : ℝ)
          ≤ ∏ _idx : BlkIdx, (C_max1 * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ))) :=
            hprod_le Finset.univ
        _ = (C_max1 * Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ))) ^ T_P := by
            simp [T_P]
        _ = C_max1 ^ T_P * (Real.exp (((ε / (T_P : ℚ) : ℚ) : ℝ) * (multRank Γ : ℝ))) ^ T_P :=
            mul_pow _ _ _
        _ = C_max1 ^ T_P * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
            congr 1
            rw [← Real.exp_nat_mul]
            congr 1
            have hTP0 : (T_P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp
        _ ≤ C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
            exact pow_le_pow_right₀ hCmax1_ge hTP_le
    -- Apply hSmith_box to relSet P to get cosetReps of size ≤ S_idx
    have hrel_diff : ∀ v ∈ relSet P, ∃ α ∈ Box, ∃ β ∈ Box, v = α - β := by
      intro v hv
      simp only [relSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hv
      obtain ⟨q, B, hB, α, hα, rfl⟩ := hv
      have hPq := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP) q)).2
      have hBsub : B ⊆ Box := fun γ hγ =>
        Finset.filter_subset _ _ (hPq.1 ▸ Finset.mem_biUnion.mpr ⟨B, hB, hγ⟩)
      have hBne : B.Nonempty := Finset.card_pos.mp (by have := hPq.2.1 B hB; omega)
      exact ⟨α, hBsub (Finset.mem_of_mem_erase hα), blkPivot B, hBsub (hblkPivot_mem B hBne), rfl⟩
    obtain ⟨cosetReps, hcoset_card, hcoset_cov⟩ := hSmith_box (relSet P) hrel_diff
    -- For each realized λ ∈ LambdaFin (witnessed by x₀) and each c ∈ cosetReps, if the coset
    -- (embedTorus K (a * x₀) * c) · subtorusOf P meets (a · Γ), pick a witness g ∈ (a · Γ) in it!
    let ratioOf (x : Fin n → Kˣ) : (idx : BlkIdx) → Fin (idx.2.1.card - 1) → Kˣ := fun idx k =>
      evalCharK ((blkEquiv idx k).1 - blkPivot idx.2.1) (a * x)
    let GoodPairs := (LambdaFin ×ˢ cosetReps).filter (fun p =>
      ∃ x₀ : Fin n → Kˣ, Realizes P x₀ ∧ ratioOf x₀ = p.1 ∧
        ∃ g ∈ embeddedCoset K Γ a,
          g ∈ subtorusTranslate (embedTorus K (a * x₀) * p.2) (subtorusOf P))
    let lamWit (lam : (idx : BlkIdx) → Fin (idx.2.1.card - 1) → Kˣ) : Option (Fin n → Kˣ) :=
      if h : ∃ x₀ : Fin n → Kˣ, Realizes P x₀ ∧ ratioOf x₀ = lam then some h.choose else none
    let GoodPairs2 := (LambdaFin ×ˢ cosetReps).filter (fun p =>
      ∃ x₀, lamWit p.1 = some x₀ ∧
        ∃ g ∈ embeddedCoset K Γ a ∩ subtorusTranslate (embedTorus K (a * x₀) * p.2) (subtorusOf P),
          (embedTorus K (a * x₀))⁻¹ * g ∈ monomialKernel (relSet P : Set (Fin n → ℤ)))
    let pickRep : ((idx : BlkIdx) → Fin (idx.2.1.card - 1) → Kˣ) × ComplexTorus n → ComplexTorus n :=
      fun p =>
        if h : ∃ x₀, lamWit p.1 = some x₀ ∧
            ∃ g ∈ embeddedCoset K Γ a ∩ subtorusTranslate (embedTorus K (a * x₀) * p.2) (subtorusOf P),
              (embedTorus K (a * x₀))⁻¹ * g ∈ monomialKernel (relSet P : Set (Fin n → ℤ)) then
          h.choose_spec.2.choose
        else 1
    let Ts : Finset (ComplexTorus n) := GoodPairs2.image pickRep
    have hTs_card : (Ts.card : ℝ) ≤ S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      have h1 : Ts.card ≤ LambdaFin.card * cosetReps.card :=
        calc Ts.card ≤ GoodPairs2.card := Finset.card_image_le
          _ ≤ (LambdaFin ×ˢ cosetReps).card := Finset.card_filter_le _ _
          _ = LambdaFin.card * cosetReps.card := Finset.card_product _ _
      have h1R : (Ts.card : ℝ) ≤ (LambdaFin.card : ℝ) * (cosetReps.card : ℝ) := by exact_mod_cast h1
      have hC0 : 0 ≤ C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) :=
        mul_nonneg (pow_nonneg (by linarith) _) (le_of_lt (Real.exp_pos _))
      calc (Ts.card : ℝ)
          ≤ (LambdaFin.card : ℝ) * (cosetReps.card : ℝ) := h1R
        _ ≤ (C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) * S_idx :=
            mul_le_mul hLambda_card hcoset_card (Nat.cast_nonneg _) hC0
        _ = S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by ring
    have hsat_le_ker : (subtorusOf P).toSubgroup ≤ monomialKernel (relSet P : Set (Fin n → ℤ)) := by
      intro h hh β hβ
      exact hh β ⟨1, one_ne_zero, by simpa using AddSubgroup.subset_closure hβ⟩
    refine ⟨Ts, hTs_card, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_image] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [pickRep, dif_pos hp']
      set x₀ := hp'.choose
      have hx₀_some : lamWit p.1 = some x₀ := hp'.choose_spec.1
      have hx₀_real : Realizes P x₀ := by
        simp only [lamWit] at hx₀_some
        split_ifs at hx₀_some with hex
        exact (Option.some.inj hx₀_some) ▸ hex.choose_spec.1
      set g₀ := hp'.choose_spec.2.choose
      obtain ⟨⟨hg₀_coset, _⟩, hg₀_ker⟩ := hp'.choose_spec.2.choose_spec
      have htr_sub : subtorusTranslate g₀ (subtorusOf P) ⊆ X := by
        rintro y ⟨h, hh, rfl⟩
        have hmem : (embedTorus K (a * x₀))⁻¹ * (g₀ * h) ∈ monomialKernel (relSet P : Set (Fin n → ℤ)) := by
          have : (embedTorus K (a * x₀))⁻¹ * (g₀ * h) = ((embedTorus K (a * x₀))⁻¹ * g₀) * h := by
            rw [mul_assoc]
          rw [this]
          exact Subgroup.mul_mem _ hg₀_ker (hsat_le_ker hh)
        have heq : embedTorus K (a * x₀) * ((embedTorus K (a * x₀))⁻¹ * (g₀ * h)) = g₀ * h := by
          rw [mul_inv_cancel_left]
        rw [← heq]
        exact hreal_in_X P hP x₀ hx₀_real _ hmem
      have hg₀_X : g₀ ∈ X := htr_sub ⟨1, Subgroup.one_mem _, (mul_one g₀).symm⟩
      exact ⟨⟨hg₀_coset, hg₀_X⟩, htr_sub⟩
    · intro x hRx
      have hlam_mem : ratioOf x ∈ LambdaFin := by
        rw [Fintype.mem_piFinset]
        intro idx
        exact (Set.Finite.mem_toFinset (hblk_bound idx).1).mpr ⟨x, hRx, fun _ => rfl⟩
      have hex_wit : ∃ x₀ : Fin n → Kˣ, Realizes P x₀ ∧ ratioOf x₀ = ratioOf x := ⟨x, hRx, rfl⟩
      set x₀ := hex_wit.choose
      have hx₀_some : lamWit (ratioOf x) = some x₀ := by simp [lamWit, hex_wit, x₀]
      have hx₀_ratio : ratioOf x₀ = ratioOf x := hex_wit.choose_spec.2
      -- Show z := (embedTorus K (a * x₀))⁻¹ * embedTorus K (a * x) ∈ monomialKernel (relSet P)
      let z : ComplexTorus n := (embedTorus K (a * x₀))⁻¹ * embedTorus K (a * x)
      have hz_ker : z ∈ monomialKernel (relSet P : Set (Fin n → ℤ)) := by
        intro v hv
        rw [Finset.mem_coe] at hv
        simp only [relSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hv
        obtain ⟨q, B, hB, α, hα, rfl⟩ := hv
        let idx : BlkIdx := ⟨q, ⟨B, hB⟩⟩
        let k : Fin (B.card - 1) := (blkEquiv idx).symm ⟨α, hα⟩
        have hk_eq := congrFun (congrFun hx₀_ratio idx) k
        have hk_val : evalCharK (α - blkPivot B) (a * x₀) = evalCharK (α - blkPivot B) (a * x) := by
          simpa [ratioOf, idx, k] using hk_eq
        have hC_eq : evalChar (α - blkPivot B) (embedTorus K (a * x₀)) =
            evalChar (α - blkPivot B) (embedTorus K (a * x)) := by
          apply Units.ext
          rw [← hevalCharK_coe, ← hevalCharK_coe, hk_val]
        have hmul : evalChar (α - blkPivot B) z =
            (evalChar (α - blkPivot B) (embedTorus K (a * x₀)))⁻¹ *
            evalChar (α - blkPivot B) (embedTorus K (a * x)) := by
          simp only [z, evalChar, Pi.mul_apply, Pi.inv_apply, mul_zpow, inv_zpow,
            Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        rw [hmul, hC_eq, inv_mul_cancel]
      obtain ⟨c, hc_mem, hz_tr⟩ := hcoset_cov z hz_ker
      have hy_tr : embedTorus K (a * x) ∈ subtorusTranslate (embedTorus K (a * x₀) * c) (subtorusOf P) := by
        obtain ⟨h, hh, hz_eq⟩ := hz_tr
        refine ⟨h, hh, ?_⟩
        calc embedTorus K (a * x) = embedTorus K (a * x₀) * z := by simp [z]
          _ = embedTorus K (a * x₀) * (c * h) := by rw [hz_eq]
          _ = (embedTorus K (a * x₀) * c) * h := by rw [mul_assoc]
      have hp_good : (ratioOf x, c) ∈ GoodPairs2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlam_mem, hc_mem⟩,
          ⟨x₀, hx₀_some, embedTorus K (a * x), ⟨⟨x, hRx.1, rfl⟩, hy_tr⟩, hz_ker⟩⟩
      refine ⟨pickRep (ratioOf x, c), Finset.mem_image_of_mem pickRep hp_good, ?_⟩
      have hp' := (Finset.mem_filter.mp hp_good).2
      simp only [pickRep, dif_pos hp']
      have hx₀_eq : hp'.choose = x₀ := Option.some.inj (hp'.choose_spec.1.symm.trans hx₀_some)
      set g_pick := hp'.choose_spec.2.choose
      have hg_tr : g_pick ∈ subtorusTranslate (embedTorus K (a * x₀) * c) (subtorusOf P) := by
        have h : g_pick ∈ subtorusTranslate (embedTorus K (a * hp'.choose) * c) (subtorusOf P) :=
          hp'.choose_spec.2.choose_spec.1.2
        rwa [hx₀_eq] at h
      -- Both embedTorus K (a * x) and g_pick lie in the same coset of subtorusOf P!
      obtain ⟨h₁, hh₁, hy_eq⟩ := hy_tr
      obtain ⟨h₂, hh₂, hg_eq⟩ := hg_tr
      ext y
      simp only [subtorusTranslate, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨h₂⁻¹ * h₁ * h, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₂) hh₁) hh, ?_⟩
        rw [hy_eq, hg_eq]
        simp [mul_assoc]
      · rintro ⟨h, hh, rfl⟩
        refine ⟨h₁⁻¹ * h₂ * h, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₁) hh₂) hh, ?_⟩
        rw [hy_eq, hg_eq]
        simp [mul_assoc]
  -- Now collect ALL candidate translates (g, subtorusOf P) across all P ∈ Profiles!
  let candPairs : Finset (ComplexTorus n × ConnectedSubtorus n) :=
    Profiles.attach.biUnion (fun P =>
      ((hprofile_translates P.1 P.2).choose).image (fun g => (g, subtorusOf P.1)))
  have hcand_card : (candPairs.card : ℝ) ≤ C_core * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
    have hnat : (candPairs.card : ℝ) ≤ ∑ P ∈ Profiles.attach, ((hprofile_translates P.1 P.2).choose.card : ℝ) := by
      have h1 : candPairs.card ≤ ∑ P ∈ Profiles.attach, (hprofile_translates P.1 P.2).choose.card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun P _ => Finset.card_image_le))
      exact_mod_cast h1
    have h2 : ∑ P ∈ Profiles.attach, ((hprofile_translates P.1 P.2).choose.card : ℝ) ≤
        (Profiles.card : ℝ) * (S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) := by
      calc ∑ P ∈ Profiles.attach, ((hprofile_translates P.1 P.2).choose.card : ℝ)
          ≤ ∑ _P ∈ Profiles.attach, (S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) :=
            Finset.sum_le_sum (fun P _ => (hprofile_translates P.1 P.2).choose_spec.1)
        _ = (Profiles.card : ℝ) * (S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) := by
            simp
    have hpos : 0 ≤ S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (le_of_lt (Real.exp_pos _))
    have h3 : (Profiles.card : ℝ) * (S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) ≤
        ((M_bound : ℝ) ^ (M_bound ^ 3)) * (S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) :=
      mul_le_mul_of_nonneg_right hProfiles_card hpos
    have h4 : ((M_bound : ℝ) ^ (M_bound ^ 3)) * (S_idx * C_tilde * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) =
        (S_idx * ((M_bound : ℝ) ^ (M_bound ^ 3)) * C_tilde) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by ring
    exact le_trans hnat (le_trans h2 (le_trans h3 (by rw [h4]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _)))))
  -- KEY LEMMA C: Every maximal translate g₀ · H₀ ⊆ X meeting (a · Γ) appears verbatim in candPairs!
  have hmax_appears : ∀ (g₀ : ComplexTorus n) (H₀ : ConnectedSubtorus n),
      IsMaximalTranslate X g₀ H₀ →
      (embeddedCoset K Γ a ∩ subtorusTranslate g₀ H₀).Nonempty →
      ∃ p ∈ candPairs, subtorusTranslate p.1 p.2 = subtorusTranslate g₀ H₀ := by
    intro g₀ H₀ hmax hne
    obtain ⟨y₀, ⟨x₀, hx₀Γ, rfl⟩, hy₀tr⟩ := hne
    have htr_eq : subtorusTranslate (embedTorus K (a * x₀)) H₀ = subtorusTranslate g₀ H₀ := by
      obtain ⟨h₀, hh₀, hy₀eq⟩ := hy₀tr
      ext y
      simp only [subtorusTranslate, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h₀ * h, Subgroup.mul_mem _ hh₀ hh, by rw [hy₀eq, mul_assoc]⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h₀⁻¹ * h, Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀) hh, by rw [hy₀eq, mul_assoc, mul_inv_cancel_left]⟩
    -- Since (embedTorus K (a * x₀)) · H₀ ⊆ X, for every j : Fin s and h ∈ H₀, f j vanishes at y₀ * h!
    -- Apply linear independence of characters on H₀ to get vanishing on every H₀-character class C ⊆ Box!
    let charClass (α₀ : Fin n → ℤ) : Finset (Fin n → ℤ) :=
      Box.filter (fun α => ∀ h ∈ H₀.toSubgroup, evalChar α h = evalChar α₀ h)
    have hclass_f_zero : ∀ (α₀ : Fin n → ℤ) (j : Fin s),
        ∑ α ∈ charClass α₀, f j α * (evalChar α (embedTorus K (a * x₀)) : ℂ) = 0 := by
      intro α₀ j
      -- Group Box by H₀-characters using linearIndependent_monoidHom directly on evalChar!
      let charOf : (Fin n → ℤ) → (H₀.toSubgroup →* ℂ) := fun α =>
        { toFun := fun h => (evalChar α h.1 : ℂ)
          map_one' := by simp [evalChar]
          map_mul' := fun u v => by simp [evalChar, mul_zpow, Finset.prod_mul_distrib] }
      let chars : Finset (H₀.toSubgroup →* ℂ) := Box.image charOf
      let coeff : (H₀.toSubgroup →* ℂ) → ℂ := fun χ =>
        ∑ α ∈ Box.filter (fun α => charOf α = χ), f j α * (evalChar α (embedTorus K (a * x₀)) : ℂ)
      have hsum_char : ∀ h : H₀.toSubgroup, ∑ χ ∈ chars, coeff χ * χ h = 0 := by
        intro h
        have h1 : ∑ χ ∈ chars, coeff χ * χ h =
            ∑ χ ∈ chars, ∑ α ∈ Box.filter (fun α => charOf α = χ),
              f j α * (evalChar α (embedTorus K (a * x₀) * h.1) : ℂ) := by
          apply Finset.sum_congr rfl
          intro χ _
          simp only [coeff, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro α hα
          have hEq := (Finset.mem_filter.mp hα).2
          have hch := congrArg (fun φ : H₀.toSubgroup →* ℂ => φ h) hEq
          have hmul : (evalChar α (embedTorus K (a * x₀) * h.1) : ℂ) =
              (evalChar α (embedTorus K (a * x₀)) : ℂ) * (evalChar α h.1 : ℂ) := by
            simp [evalChar, mul_zpow, Finset.prod_mul_distrib]
          rw [hmul, mul_assoc]
          exact congrArg (fun z => f j α * ((evalChar α (embedTorus K (a * x₀)) : ℂ) * z)) hch.symm
        rw [h1, ← Finset.sum_biUnion]
        · have hunion : chars.biUnion (fun χ => Box.filter (fun α => charOf α = χ)) = Box := by
            ext α
            simp only [Finset.mem_biUnion, Finset.mem_filter, chars, Finset.mem_image]
            constructor
            · rintro ⟨_, _, hα, _⟩; exact hα
            · intro hα; exact ⟨charOf α, ⟨α, hα, rfl⟩, hα, rfl⟩
          rw [hunion]
          have hinX : embedTorus K (a * x₀) * h.1 ∈ X :=
            hmax.1 (htr_eq ▸ ⟨h.1, h.2, rfl⟩)
          exact hinX j
        · intro χ₁ _ χ₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro α h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      have hli : LinearIndependent ℂ (fun χ : chars => (χ.1 : H₀.toSubgroup → ℂ)) :=
        (linearIndependent_monoidHom H₀.toSubgroup ℂ).comp Subtype.val Subtype.val_injective
      have hlin0 : ∑ χ : chars, coeff χ.1 • (χ.1 : H₀.toSubgroup → ℂ) = 0 := by
        ext h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have := hsum_char h
        rw [← Finset.sum_attach chars (fun χ => coeff χ * χ h)] at this
        exact this
      have hcoeff0 := (Fintype.linearIndependent_iff.mp hli) (fun χ => coeff χ.1) hlin0
      by_cases hmem : charOf α₀ ∈ chars
      · have h0 := hcoeff0 ⟨charOf α₀, hmem⟩
        have hfilt : charClass α₀ = Box.filter (fun α => charOf α = charOf α₀) := by
          ext α
          simp only [charClass, Finset.mem_filter, and_congr_right_iff]
          intro _
          constructor
          · intro h; ext ⟨u, hu⟩; exact congrArg Units.val (h u hu)
          · intro h u hu
            have := congrArg (fun φ : H₀.toSubgroup →* ℂ => φ ⟨u, hu⟩) h
            exact Units.ext this
        rw [hfilt]; exact h0
      · have hemp : charClass α₀ = ∅ := by
          ext α
          simp only [charClass, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hα hEq
          apply hmem
          have hch : charOf α = charOf α₀ := by ext ⟨u, hu⟩; exact congrArg Units.val (hEq u hu)
          rw [← hch]; exact Finset.mem_image_of_mem charOf hα
        rw [hemp, Finset.sum_empty]
    -- Descend along K-basis using hXK_iff: for every q and every charClass α₀,
    -- ∑_{α ∈ charClass α₀} gK q α * (evalCharK α (a * x₀)) = 0!
    have hclass_gK_zero : ∀ (α₀ : Fin n → ℤ) (q : Fin Q),
        ∑ α ∈ charClass α₀, gK q α * (evalCharK α (a * x₀) : K) = 0 := by
      intro α₀ q
      exact ((hXK_iff (charClass α₀) (Finset.filter_subset _ _) (fun α => (evalCharK α (a * x₀) : K))).mpr
        (fun j => by simpa [hevalCharK_coe] using hclass_f_zero α₀ j)) q
    -- Refine each Sq q ∩ charClass α₀ into minimal vanishing blocks to build a profile P ∈ Profiles!
    have hpart_q : ∀ q : Qnz,
        ∃ Pq : Finset (Finset (Fin n → ℤ)),
          Pq ∈ validPart q ∧
          (∀ B ∈ Pq,
            (∑ α ∈ B, gK q.1 α * (evalCharK α (a * x₀) : K) = 0) ∧
            (∀ J : Finset (Fin n → ℤ), J ⊂ B → J.Nonempty →
              ∑ α ∈ J, gK q.1 α * (evalCharK α (a * x₀) : K) ≠ 0) ∧
            (∀ α ∈ B, ∀ β ∈ B, ∀ h ∈ H₀.toSubgroup, evalChar (α - β) h = 1)) := by
      intro q
      -- Collect the distinct equivalence classes `Sq q ∩ charClass α₀` covering `Sq q`!
      let classes : Finset (Finset (Fin n → ℤ)) :=
        (Sq q.1).image (fun α₀ => (Sq q.1).filter (fun α => ∀ h ∈ H₀.toSubgroup, evalChar α h = evalChar α₀ h))
      have hclass_part : ∀ C ∈ classes,
          ∃ PC : Finset (Finset (Fin n → ℤ)),
            PC.biUnion id = C ∧
            (∀ B ∈ PC, 2 ≤ B.card ∧
              (∑ α ∈ B, gK q.1 α * (evalCharK α (a * x₀) : K) = 0) ∧
              (∀ J : Finset (Fin n → ℤ), J ⊂ B → J.Nonempty →
                ∑ α ∈ J, gK q.1 α * (evalCharK α (a * x₀) : K) ≠ 0)) ∧
            (∀ B₁ ∈ PC, ∀ B₂ ∈ PC, B₁ ≠ B₂ → Disjoint B₁ B₂) := by
        intro C hC
        rw [Finset.mem_image] at hC
        obtain ⟨α₀, _, rfl⟩ := hC
        apply exists_minimal_vanishing_partition
        · intro α hα
          have hαSq : α ∈ Sq q.1 := (Finset.mem_filter.mp hα).1
          exact mul_ne_zero (Finset.mem_filter.mp hαSq).2 (Units.ne_zero _)
        · have hsub : (Sq q.1).filter (fun α => ∀ h ∈ H₀.toSubgroup, evalChar α h = evalChar α₀ h) ⊆ charClass α₀ := by
            intro α hα
            simp only [Finset.mem_filter, charClass, Sq] at hα ⊢
            exact ⟨hα.1.1, hα.2⟩
          rw [← hclass_gK_zero α₀ q.1]
          apply Finset.sum_subset hsub
          intro α hα hnot
          simp only [charClass, Finset.mem_filter, Sq, not_and] at hα hnot
          have h0 : gK q.1 α = 0 := by
            by_contra hne
            exact hnot ⟨hα.1, hne⟩ hα.2
          simp [h0]
      let Pq : Finset (Finset (Fin n → ℤ)) :=
        classes.attach.biUnion (fun C => (hclass_part C.1 C.2).choose)
      have hclasses_disj : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Finset.mem_image] at hC₁ hC₂
        obtain ⟨α₁, _, rfl⟩ := hC₁
        obtain ⟨α₂, _, rfl⟩ := hC₂
        rw [Finset.disjoint_left]
        intro α h₁ h₂
        apply hne
        ext β
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        constructor <;> intro h u hu
        · rw [h u hu, ← h1 u hu, h2 u hu]
        · rw [h u hu, ← h2 u hu, h1 u hu]
      have hU : Pq.biUnion id = Sq q.1 := by
        ext α
        simp only [Pq, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, id_eq]
        constructor
        · rintro ⟨B, ⟨C, hC, hBC⟩, hαB⟩
          have hαC : α ∈ C := (hclass_part C hC).choose_spec.1 ▸ Finset.mem_biUnion.mpr ⟨B, hBC, hαB⟩
          rw [Finset.mem_image] at hC
          obtain ⟨α₀, _, rfl⟩ := hC
          exact (Finset.mem_filter.mp hαC).1
        · intro hαSq
          let C := (Sq q.1).filter (fun β => ∀ h ∈ H₀.toSubgroup, evalChar β h = evalChar α h)
          have hC : C ∈ classes := Finset.mem_image_of_mem _ hαSq
          have hαC : α ∈ C := Finset.mem_filter.mpr ⟨hαSq, fun _ _ => rfl⟩
          have hαu : α ∈ (hclass_part C hC).choose.biUnion id :=
            (hclass_part C hC).choose_spec.1.symm ▸ hαC
          rw [Finset.mem_biUnion] at hαu
          obtain ⟨B, hBC, hαB⟩ := hαu
          exact ⟨B, ⟨C, hC, hBC⟩, hαB⟩
      have hdisj : ∀ B₁ ∈ Pq, ∀ B₂ ∈ Pq, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
        intro B₁ hB₁ B₂ hB₂ hne
        simp only [Pq, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hB₁ hB₂
        obtain ⟨C₁, hC₁, hB₁C₁⟩ := hB₁
        obtain ⟨C₂, hC₂, hB₂C₂⟩ := hB₂
        by_cases hCeq : C₁ = C₂
        · subst hCeq
          exact (hclass_part C₁ hC₁).choose_spec.2.2 B₁ hB₁C₁ B₂ hB₂C₂ hne
        · have hsub₁ : B₁ ⊆ C₁ := fun x hx => (hclass_part C₁ hC₁).choose_spec.1 ▸ Finset.mem_biUnion.mpr ⟨B₁, hB₁C₁, hx⟩
          have hsub₂ : B₂ ⊆ C₂ := fun x hx => (hclass_part C₂ hC₂).choose_spec.1 ▸ Finset.mem_biUnion.mpr ⟨B₂, hB₂C₂, hx⟩
          exact Disjoint.mono hsub₁ hsub₂ (hclasses_disj C₁ hC₁ C₂ hC₂ hCeq)
      have hPq_valid : Pq ∈ validPart q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun B hB => Finset.mem_powerset.mpr
          (fun α hα => hU ▸ Finset.mem_biUnion.mpr ⟨B, hB, hα⟩)), hU, ?_, hdisj⟩
        intro B hB
        simp only [Pq, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hB
        obtain ⟨C, hC, hBC⟩ := hB
        exact ((hclass_part C hC).choose_spec.2.1 B hBC).1
      refine ⟨Pq, hPq_valid, ?_⟩
      intro B hB
      simp only [Pq, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hB
      obtain ⟨C, hC, hBC⟩ := hB
      obtain ⟨_, hBsum, hBmin⟩ := (hclass_part C hC).choose_spec.2.1 B hBC
      refine ⟨hBsum, hBmin, ?_⟩
      intro α hα β hβ h hh
      have hαC : α ∈ C := (hclass_part C hC).choose_spec.1 ▸ Finset.mem_biUnion.mpr ⟨B, hBC, hα⟩
      have hβC : β ∈ C := (hclass_part C hC).choose_spec.1 ▸ Finset.mem_biUnion.mpr ⟨B, hBC, hβ⟩
      rw [Finset.mem_image] at hC
      obtain ⟨α₀, _, rfl⟩ := hC
      have h1 := (Finset.mem_filter.mp hαC).2 h hh
      have h2 := (Finset.mem_filter.mp hβC).2 h hh
      rw [evalChar_sub, h1, h2, div_self']
    let P : (q : Qnz) → Finset (Finset (Fin n → ℤ)) := fun q => (hpart_q q).choose
    have hP_mem : P ∈ Profiles := Fintype.mem_piFinset.mpr (fun q => (hpart_q q).choose_spec.1)
    have hRx₀ : Realizes P x₀ := ⟨hx₀Γ, fun q B hB =>
      ⟨((hpart_q q).choose_spec.2 B hB).1, ((hpart_q q).choose_spec.2 B hB).2.1⟩⟩
    -- Show H₀.toSubgroup ≤ monomialKernel (relSet P), hence H₀.toSubgroup ≤ (subtorusOf P).toSubgroup!
    have hH₀_le : H₀.toSubgroup ≤ (subtorusOf P).toSubgroup := by
      apply subtorus_le_satClosure_of_le_monomialKernel
      intro h hh v hv
      rw [Finset.mem_coe] at hv
      simp only [relSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hv
      obtain ⟨q, B, hB, α, hα, rfl⟩ := hv
      have hPq := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hP_mem) q)).2
      have hBne : B.Nonempty := Finset.card_pos.mp (by have := hPq.2.1 B hB; omega)
      exact ((hpart_q q).choose_spec.2 B hB).2.2 α (Finset.mem_of_mem_erase hα)
        (blkPivot B) (hblkPivot_mem B hBne) h hh
    obtain ⟨g_p, hgp_Ts, hgp_eq⟩ := (hprofile_translates P hP_mem).choose_spec.2.2 x₀ hRx₀
    have hgp_cand : (g_p, subtorusOf P) ∈ candPairs :=
      Finset.mem_biUnion.mpr ⟨⟨P, hP_mem⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hgp_Ts⟩
    have hgp_sub_X : subtorusTranslate g_p (subtorusOf P) ⊆ X :=
      ((hprofile_translates P hP_mem).choose_spec.2.1 g_p hgp_Ts).2
    have hinc : subtorusTranslate g₀ H₀ ⊆ subtorusTranslate g_p (subtorusOf P) := by
      rw [← htr_eq, ← hgp_eq]
      rintro y ⟨h, hh, rfl⟩
      exact ⟨h, hH₀_le hh, rfl⟩
    exact ⟨(g_p, subtorusOf P), hgp_cand, hmax.2 g_p (subtorusOf P) hgp_sub_X hinc⟩
  -- Filter candPairs to maximal translates and deduplicate by the set `subtorusTranslate p.1 p.2`!
  let maxCand : Finset (ComplexTorus n × ConnectedSubtorus n) :=
    candPairs.filter (fun p => IsMaximalTranslate X p.1 p.2)
  let distinctSets : Finset (Set (ComplexTorus n)) :=
    maxCand.image (fun p => subtorusTranslate p.1 p.2)
  let L : ℕ := distinctSets.card
  let eL : Fin L ≃ distinctSets := (Fintype.equivFinOfCardEq (by simp [L])).symm
  have hrep_ex : ∀ ℓ : Fin L, ∃ p ∈ maxCand, subtorusTranslate p.1 p.2 = (eL ℓ).1 := by
    intro ℓ
    have hmem := (eL ℓ).2
    rw [Finset.mem_image] at hmem
    exact hmem
  let g : Fin L → ComplexTorus n := fun ℓ => (hrep_ex ℓ).choose.1
  let H : Fin L → ConnectedSubtorus n := fun ℓ => (hrep_ex ℓ).choose.2
  have hrep_mem : ∀ ℓ : Fin L, (g ℓ, H ℓ) ∈ maxCand := fun ℓ => (hrep_ex ℓ).choose_spec.1
  have hrep_eq : ∀ ℓ : Fin L, subtorusTranslate (g ℓ) (H ℓ) = (eL ℓ).1 := fun ℓ => (hrep_ex ℓ).choose_spec.2
  have hcand_prop : ∀ p ∈ candPairs, p.1 ∈ embeddedCoset K Γ a ∩ X ∧ subtorusTranslate p.1 p.2 ⊆ X := by
    intro p hp
    simp only [candPairs, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_image] at hp
    obtain ⟨P, hP, gp, hgp, rfl⟩ := hp
    exact (hprofile_translates P hP).choose_spec.2.1 gp hgp
  refine ⟨L, g, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ; exact (hcand_prop _ (Finset.mem_filter.mp (hrep_mem ℓ)).1).1
  · intro ℓ; exact (hcand_prop _ (Finset.mem_filter.mp (hrep_mem ℓ)).1).2
  · ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hyc, hyX⟩
      obtain ⟨H₀, hmax₀⟩ := exists_maximal_translate X y hyX
      obtain ⟨p, hpcand, hpeq⟩ := hmax_appears y H₀ hmax₀ ⟨y, hyc, ⟨1, Subgroup.one_mem _, (mul_one y).symm⟩⟩
      have hpmax : p ∈ maxCand := Finset.mem_filter.mpr ⟨hpcand, by
        refine ⟨hpeq ▸ hmax₀.1, fun g' H' hsub hinc => ?_⟩
        rw [hpeq] at hinc ⊢; exact hmax₀.2 g' H' hsub hinc⟩
      have hset_mem : subtorusTranslate p.1 p.2 ∈ distinctSets :=
        Finset.mem_image_of_mem _ hpmax
      let ℓ : Fin L := eL.symm ⟨subtorusTranslate p.1 p.2, hset_mem⟩
      refine ⟨ℓ, hyc, ?_⟩
      rw [hrep_eq ℓ]
      simp only [ℓ, Equiv.apply_symm_apply, hpeq]
      exact ⟨1, Subgroup.one_mem _, (mul_one y).symm⟩
    · rintro ⟨ℓ, hyc, hytr⟩
      exact ⟨hyc, (hcand_prop _ (Finset.mem_filter.mp (hrep_mem ℓ)).1).2 hytr⟩
  · intro g₀ H₀ hmax₀ hne₀
    obtain ⟨p, hpcand, hpeq⟩ := hmax_appears g₀ H₀ hmax₀ hne₀
    have hpmax : p ∈ maxCand := Finset.mem_filter.mpr ⟨hpcand, by
      refine ⟨hpeq ▸ hmax₀.1, fun g' H' hsub hinc => ?_⟩
      rw [hpeq] at hinc ⊢; exact hmax₀.2 g' H' hsub hinc⟩
    have hset_mem : subtorusTranslate p.1 p.2 ∈ distinctSets := Finset.mem_image_of_mem _ hpmax
    let ℓ : Fin L := eL.symm ⟨subtorusTranslate p.1 p.2, hset_mem⟩
    refine ⟨ℓ, ?_⟩
    rw [hrep_eq ℓ]
    simp [ℓ, hpeq]
  · intro ℓ; exact (Finset.mem_filter.mp (hrep_mem ℓ)).2
  · intro ℓ₁ ℓ₂ heq
    rw [hrep_eq ℓ₁, hrep_eq ℓ₂] at heq
    exact eL.injective (Subtype.ext heq)
  · have hL_le : L ≤ candPairs.card :=
      le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    exact le_trans (by exact_mod_cast hL_le) hcand_card

/-! ### Part 5: Theorem 1.3 and Corollary 6.5 -/

/-- **Theorem 1.3:** Quantitative subexponential uniform toric Mordell–Lang, including all
maximal translates and total projective degree bound. Parameterized on our proved Hadamard
minor bounds (`hHadBox`, wired in `Paper/Statements.lean` from `DescentSmith.lean`). -/
theorem theorem_1_3_toric_mordell_lang_of_hadamard
    {n : ℕ} (hn : 1 ≤ n)
    (hMT1 : ∀ m, 1 ≤ m → UnitEquationBound m)
    (toric : ToricVarietyInterface n)
    (hSmith : SmithMinorWitnessInput n)
    (hHadBox : ∀ {D ρ : ℕ}, 1 ≤ D → ρ ≤ n → ∀ (B₀ : Matrix (Fin ρ) (Fin ρ) ℝ),
      (∀ i : Fin ρ, ∃ α ∈ monomialBox n D, ∃ β ∈ monomialBox n D,
        ∃ cols : Fin ρ ↪ Fin n, ∀ j : Fin ρ, B₀ i j = (α (cols j) : ℝ) - (β (cols j) : ℝ)) →
      |B₀.det| ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n)
    (D : ℕ) (hD : 1 ≤ D) (d : ℕ) (hd : 1 ≤ d) (ε : ℚ) (hε : 0 < ε) :
    ∃ C_ML : ℝ, 1 ≤ C_ML ∧
      ∀ (K : Subfield ℂ) [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin n → Kˣ) (X : Set (ComplexTorus n)),
            toric.IsZariskiClosed X → toric.projDeg X ≤ D →
            ∃ (L : ℕ) (g : Fin L → ComplexTorus n) (H : Fin L → ConnectedSubtorus n),
              (∀ ℓ, g ℓ ∈ embeddedCoset K Γ a ∩ X) ∧
              (∀ ℓ, subtorusTranslate (g ℓ) (H ℓ) ⊆ X) ∧
              (embeddedCoset K Γ a ∩ X =
                ⋃ ℓ : Fin L, (embeddedCoset K Γ a ∩ subtorusTranslate (g ℓ) (H ℓ))) ∧
              (∀ (g₀ : ComplexTorus n) (H₀ : ConnectedSubtorus n),
                IsMaximalTranslate X g₀ H₀ →
                (embeddedCoset K Γ a ∩ subtorusTranslate g₀ H₀).Nonempty →
                toric.projDeg (subtorusTranslate g₀ H₀) ≤ D ^ n ∧
                ∃ ℓ : Fin L, subtorusTranslate (g ℓ) (H ℓ) = subtorusTranslate g₀ H₀) ∧
              (∀ ℓ, IsMaximalTranslate X (g ℓ) (H ℓ)) ∧
              (∀ ℓ₁ ℓ₂, subtorusTranslate (g ℓ₁) (H ℓ₁) = subtorusTranslate (g ℓ₂) (H ℓ₂) →
                ℓ₁ = ℓ₂) ∧
              ((L : ℝ) ≤ C_ML * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) ∧
              ((∑ ℓ : Fin L, (toric.projDeg (subtorusTranslate (g ℓ) (H ℓ)) : ℝ)) ≤
                (D : ℝ) ^ n * C_ML * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) := by
  classical
  let BoxZ : Finset (Fin n → ℤ) := (monomialBox n D).image (fun α i => (α i : ℤ))
  have hBoxZ_card : BoxZ.card ≤ Mbox n D := by
    calc BoxZ.card ≤ (monomialBox n D).card := Finset.card_image_le
      _ = Mbox n D := ToricUnitEquations.card_monomialBox n D
  have hMbox_pos : 1 ≤ Mbox n D := by
    rw [← ToricUnitEquations.card_monomialBox n D]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.zero_lt_succ D)), by simp⟩⟩
  let S_idx : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n
  have hSidx_ge : 1 ≤ S_idx := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    have hDn : (1 : ℝ) ≤ (D : ℝ) ^ n := one_le_pow₀ (Nat.one_le_cast.mpr hD)
    nlinarith
  have hSmith_box : ∀ R : Finset (Fin n → ℤ),
      (∀ v ∈ R, ∃ α ∈ BoxZ, ∃ β ∈ BoxZ, v = α - β) →
      ∃ cosetReps : Finset (ComplexTorus n),
        (cosetReps.card : ℝ) ≤ S_idx ∧
        (∀ x ∈ monomialKernel (R : Set (Fin n → ℤ)),
          ∃ c ∈ cosetReps, x ∈ subtorusTranslate c (satClosure (R : Set (Fin n → ℤ)))) := by
    intro R hR
    obtain ⟨ρ, hρ, rows, cols, cosetReps, hrows_mem, hcard_det, hcov_rep⟩ := hSmith.minor_witness R
    let B₀ : Matrix (Fin ρ) (Fin ρ) ℝ := Matrix.of (fun i j => (rows i (cols j) : ℝ))
    have hB₀_rows : ∀ i : Fin ρ, ∃ α ∈ monomialBox n D, ∃ β ∈ monomialBox n D,
        ∃ c : Fin ρ ↪ Fin n, ∀ j : Fin ρ, B₀ i j = (α (c j) : ℝ) - (β (c j) : ℝ) := by
      intro i
      obtain ⟨αZ, hαZ, βZ, hβZ, hrow_eq⟩ := hR (rows i) (hrows_mem i)
      rw [Finset.mem_image] at hαZ hβZ
      obtain ⟨α, hα, rfl⟩ := hαZ
      obtain ⟨β, hβ, rfl⟩ := hβZ
      refine ⟨α, hα, β, hβ, cols, fun j => ?_⟩
      simp only [B₀, Matrix.of_apply, hrow_eq, Pi.sub_apply]
      push_cast; rfl
    have hdet_le : |B₀.det| ≤ S_idx := hHadBox hD hρ B₀ hB₀_rows
    exact ⟨cosetReps, le_trans hcard_det hdet_le, hcov_rep⟩
  obtain ⟨C_ML, hCML1, hcore⟩ := toric_ml_core_box hn hMT1 BoxZ (Mbox n D) hBoxZ_card hMbox_pos S_idx hSidx_ge hSmith_box d hd ε hε
  refine ⟨C_ML, hCML1, ?_⟩
  intro K _ hKd Γ hΓ a X hXcl hXdeg
  by_cases hXne : X.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    refine ⟨0, Fin.elim0, Fin.elim0, fun ℓ => Fin.elim0 ℓ, fun ℓ => Fin.elim0 ℓ,
      by ext y; simp, ?_, fun ℓ => Fin.elim0 ℓ, fun ℓ => Fin.elim0 ℓ, ?_, ?_⟩
    · intro g₀ H₀ hmax hne
      obtain ⟨y, _, hyH⟩ := hne
      exact False.elim (hmax.1 hyH)
    · simp only [Nat.cast_zero]; exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    · simp only [Fin.sum_univ_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt (Real.exp_pos _))
  obtain ⟨s, f, hs_le, hX_eq⟩ := toric.eq_deg D X hD hXcl hXne hXdeg
  let fZ : Fin s → (Fin n → ℤ) → ℂ := fun j β =>
    if h : ∀ i, 0 ≤ β i then f j (fun i => (β i).toNat) else 0
  have hX_box : X = {y : ComplexTorus n | ∀ j : Fin s, ∑ α ∈ BoxZ, fZ j α * (evalChar α y : ℂ) = 0} := by
    rw [hX_eq]
    ext y
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' (fun j => ?_)
    have hinj : Function.Injective (fun (α : Fin n → ℕ) (i : Fin n) => (α i : ℤ)) := by
      intro α₁ α₂ h; ext i; exact Int.ofNat.inj (congrFun h i)
    have hsum_eq : ∑ α ∈ BoxZ, fZ j α * (evalChar α y : ℂ) = evalBoxPoly (D := D) (f j) y := by
      simp only [BoxZ, evalBoxPoly]
      rw [Finset.sum_image (fun x _ z _ h => hinj h)]
      apply Finset.sum_congr rfl
      intro α _
      have hnn : ∀ i, (0 : ℤ) ≤ (α i : ℤ) := fun i => Int.natCast_nonneg _
      simp only [fZ, dif_pos hnn, Int.toNat_natCast, evalMonomial_eq_evalChar]
    rw [hsum_eq]
  obtain ⟨L, g, H, hgm, hsub, hcov, hmax_app, hall_max, huniq, hL_le⟩ :=
    hcore K hKd Γ hΓ a s fZ hs_le
  rw [← hX_box] at hgm hsub hcov hmax_app hall_max
  have hdeg_le : ∀ ℓ : Fin L, toric.projDeg (subtorusTranslate (g ℓ) (H ℓ)) ≤ D ^ n :=
    fun ℓ => toric.max_deg D X (g ℓ) (H ℓ) hD hXcl hXdeg (hall_max ℓ)
  have htot_deg : (∑ ℓ : Fin L, (toric.projDeg (subtorusTranslate (g ℓ) (H ℓ)) : ℝ)) ≤
      (D : ℝ) ^ n * C_ML * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
    calc ∑ ℓ : Fin L, (toric.projDeg (subtorusTranslate (g ℓ) (H ℓ)) : ℝ)
        ≤ ∑ _ℓ : Fin L, ((D : ℝ) ^ n) := Finset.sum_le_sum (fun ℓ _ => by exact_mod_cast hdeg_le ℓ)
      _ = (L : ℝ) * (D : ℝ) ^ n := by simp
      _ ≤ (C_ML * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) * (D : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = (D : ℝ) ^ n * C_ML * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by ring
  refine ⟨L, g, H, hgm, hsub, hcov, ?_, hall_max, huniq, hL_le, htot_deg⟩
  intro g₀ H₀ hmax₀ hne₀
  exact ⟨toric.max_deg D X g₀ H₀ hD hXcl hXdeg hmax₀, hmax_app g₀ H₀ hmax₀ hne₀⟩

/-- **Corollary 6.5:** $S$-unit and Laurent-polynomial forms of uniform toric Mordell–Lang,
using our proved Hadamard minor bound for both ordinary-box and shifted-Laurent minor bounds! -/
theorem corollary_6_5_sunit_and_laurent_ml_of_hadamard
    {n : ℕ} (hn : 1 ≤ n)
    (hMT1 : ∀ m, 1 ≤ m → UnitEquationBound m)
    (hDir : DirichletSUnitRankInput)
    (toric : ToricVarietyInterface n)
    (hSmith : SmithMinorWitnessInput n)
    (hHadBox : ∀ {D ρ : ℕ}, 1 ≤ D → ρ ≤ n → ∀ (B₀ : Matrix (Fin ρ) (Fin ρ) ℝ),
      (∀ i : Fin ρ, ∃ α ∈ monomialBox n D, ∃ β ∈ monomialBox n D,
        ∃ cols : Fin ρ ↪ Fin n, ∀ j : Fin ρ, B₀ i j = (α (cols j) : ℝ) - (β (cols j) : ℝ)) →
      |B₀.det| ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n)
    (D D₀ : ℕ) (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (d : ℕ) (hd : 1 ≤ d) (ε : ℚ) (hε : 0 < ε) :
    (∃ C_MLS : ℝ, 1 ≤ C_MLS ∧
      ∀ (K : Subfield ℂ) [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
          (s : ℕ), S.card ≤ s →
          ∀ (a : Fin n → Kˣ) (X : Set (ComplexTorus n)),
            toric.IsZariskiClosed X → toric.projDeg X ≤ D →
            ∃ (L : ℕ) (g : Fin L → ComplexTorus n) (H : Fin L → ConnectedSubtorus n),
              (∀ ℓ, IsMaximalTranslate X (g ℓ) (H ℓ)) ∧
              (∀ ℓ, (embeddedCoset K (sUnitPowSubgroup K S n) a ∩
                subtorusTranslate (g ℓ) (H ℓ)).Nonempty) ∧
              (embeddedCoset K (sUnitPowSubgroup K S n) a ∩ X =
                ⋃ ℓ : Fin L, (embeddedCoset K (sUnitPowSubgroup K S n) a ∩
                  subtorusTranslate (g ℓ) (H ℓ))) ∧
              ((L : ℝ) ≤ C_MLS * Real.exp ((ε : ℝ) * (s : ℝ)))) ∧
    (∃ C_Laur : ℝ, 1 ≤ C_Laur ∧
      ∀ (K : Subfield ℂ) [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin n → Kˣ) (s : ℕ) (f : Fin s → (Fin n → ℤ) → ℂ),
            let X : Set (ComplexTorus n) :=
              {y | ∀ j : Fin s, evalLaurentPoly (D₀ := D₀) (f j) y = 0}
            ∃ (L : ℕ) (g : Fin L → ComplexTorus n) (H : Fin L → ConnectedSubtorus n),
              (∀ ℓ, IsMaximalTranslate X (g ℓ) (H ℓ)) ∧
              (∀ ℓ, (embeddedCoset K Γ a ∩ subtorusTranslate (g ℓ) (H ℓ)).Nonempty) ∧
              (embeddedCoset K Γ a ∩ X =
                ⋃ ℓ : Fin L, (embeddedCoset K Γ a ∩ subtorusTranslate (g ℓ) (H ℓ))) ∧
              ((L : ℝ) ≤ C_Laur * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)))) := by
  classical
  constructor
  · have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨C_ML, hCML1, hML⟩ :=
      theorem_1_3_toric_mordell_lang_of_hadamard hn hMT1 toric hSmith hHadBox D hD d hd
        (ε / (n : ℚ)) (div_pos hε hn_pos)
    let C_MLS : ℝ := C_ML * Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ))
    have hCMLS1 : 1 ≤ C_MLS := by
      have hexp1 : 1 ≤ Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
        rw [Real.one_le_exp_iff]; positivity
      nlinarith
    refine ⟨C_MLS, hCMLS1, ?_⟩
    intro K _ hKd S s hSs a X hXcl hXdeg
    have hSfin := hDir.finite_rank K S
    have hSrank := hDir.rank_le K d hd hKd S
    obtain ⟨hPfin, hPrank⟩ := multRank_pi_subgroup_le n (sUnitSubgroup K S) hSfin
    obtain ⟨L, g, H, hgm, _, hcov, _, hall_max, _, hL_le, _⟩ :=
      hML K hKd (sUnitPowSubgroup K S n) hPfin a X hXcl hXdeg
    refine ⟨L, g, H, hall_max, ?_, hcov, ?_⟩
    · intro ℓ
      exact ⟨g ℓ, (hgm ℓ).1, ⟨1, Subgroup.one_mem _, (mul_one _).symm⟩⟩
    · have hrank_bound : (multRank (sUnitPowSubgroup K S n) : ℝ) ≤ (n : ℝ) * ((d - 1 : ℕ) + (s : ℝ)) := by
        have hnat : multRank (sUnitPowSubgroup K S n) ≤ n * ((d - 1) + s) :=
          le_trans hPrank (Nat.mul_le_mul_left n (le_trans hSrank (Nat.add_le_add_left hSs _)))
        have hcast : (multRank (sUnitPowSubgroup K S n) : ℝ) ≤ ((n * ((d - 1) + s) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_mul, Nat.cast_add] using hcast
      have hexp_le : Real.exp (((ε / (n : ℚ) : ℚ) : ℝ) * (multRank (sUnitPowSubgroup K S n) : ℝ)) ≤
          Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ)) * Real.exp ((ε : ℝ) * (s : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hεn : (0 : ℝ) ≤ ((ε / (n : ℚ) : ℚ) : ℝ) := by exact_mod_cast (le_of_lt (div_pos hε hn_pos))
        have h1 := mul_le_mul_of_nonneg_left hrank_bound hεn
        have hrhs : ((ε / (n : ℚ) : ℚ) : ℝ) * ((n : ℝ) * ((d - 1 : ℕ) + (s : ℝ))) =
            (ε : ℝ) * ((d - 1 : ℕ) : ℝ) + (ε : ℝ) * (s : ℝ) := by
          push_cast; field_simp
        linarith
      calc (L : ℝ)
          ≤ C_ML * Real.exp (((ε / (n : ℚ) : ℚ) : ℝ) * (multRank (sUnitPowSubgroup K S n) : ℝ)) := hL_le
        _ ≤ C_ML * (Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ)) * Real.exp ((ε : ℝ) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by linarith)
        _ = C_MLS * Real.exp ((ε : ℝ) * (s : ℝ)) := by simp [C_MLS, mul_assoc]
  · -- Part (2): Laurent polynomials in [-D₀, D₀]^n; shift α, β ∈ [-D₀, D₀]^n by +D₀ into
    -- monomialBox n (2 * n * D₀), so hHadBox bounds |B₀.det| ≤ 2^{n/2} (2 n D₀)^n!
    let BoxL := laurentBox n D₀
    let M_L : ℕ := BoxL.card
    have hML_pos : 1 ≤ M_L := by
      refine Finset.card_pos.mpr ⟨0, Fintype.mem_piFinset.mpr (fun _ => Finset.mem_Icc.mpr
        ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg D₀), Int.natCast_nonneg D₀⟩)⟩
    let D_shift : ℕ := 2 * n * D₀
    have hDshift_pos : 1 ≤ D_shift := by
      have h1 : 1 ≤ n * D₀ := Nat.mul_pos hn hD₀
      show 1 ≤ 2 * n * D₀
      calc 1 ≤ n * D₀ := h1
        _ ≤ 2 * (n * D₀) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * n * D₀ := by ring
    let S_idxL : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * (D_shift : ℝ) ^ n
    have hSidxL_ge : 1 ≤ S_idxL := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
      have hDn : (1 : ℝ) ≤ (D_shift : ℝ) ^ n := one_le_pow₀ (Nat.one_le_cast.mpr hDshift_pos)
      nlinarith
    have hSmith_L : ∀ R : Finset (Fin n → ℤ),
        (∀ v ∈ R, ∃ α ∈ BoxL, ∃ β ∈ BoxL, v = α - β) →
        ∃ cosetReps : Finset (ComplexTorus n),
          (cosetReps.card : ℝ) ≤ S_idxL ∧
          (∀ x ∈ monomialKernel (R : Set (Fin n → ℤ)),
            ∃ c ∈ cosetReps, x ∈ subtorusTranslate c (satClosure (R : Set (Fin n → ℤ)))) := by
      intro R hR
      obtain ⟨ρ, hρ, rows, cols, cosetReps, hrows_mem, hcard_det, hcov_rep⟩ := hSmith.minor_witness R
      let B₀ : Matrix (Fin ρ) (Fin ρ) ℝ := Matrix.of (fun i j => (rows i (cols j) : ℝ))
      have hB₀_rows : ∀ i : Fin ρ, ∃ α ∈ monomialBox n D_shift, ∃ β ∈ monomialBox n D_shift,
          ∃ c : Fin ρ ↪ Fin n, ∀ j : Fin ρ, B₀ i j = (α (c j) : ℝ) - (β (c j) : ℝ) := by
        intro i
        obtain ⟨αZ, hαZ, βZ, hβZ, hrow_eq⟩ := hR (rows i) (hrows_mem i)
        have hα_bd : ∀ k : Fin n, -(D₀ : ℤ) ≤ αZ k ∧ αZ k ≤ (D₀ : ℤ) :=
          fun k => Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hαZ) k)
        have hβ_bd : ∀ k : Fin n, -(D₀ : ℤ) ≤ βZ k ∧ βZ k ≤ (D₀ : ℤ) :=
          fun k => Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hβZ) k)
        let αN : Fin n → ℕ := fun k => (αZ k + (D₀ : ℤ)).toNat
        let βN : Fin n → ℕ := fun k => (βZ k + (D₀ : ℤ)).toNat
        have hαN_mem : αN ∈ monomialBox n D_shift := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => Finset.mem_range.mpr ?_), ?_⟩
          · have hk := hα_bd k
            have hle : αN k ≤ 2 * D₀ := by
              have : ((αN k : ℕ) : ℤ) = αZ k + (D₀ : ℤ) := Int.toNat_of_nonneg (by linarith)
              omega
            have h2n : 2 * D₀ ≤ D_shift := by
              have : 1 * (2 * D₀) ≤ n * (2 * D₀) := Nat.mul_le_mul_right _ hn
              simp only [D_shift]; linarith
            omega
          · calc ∑ k : Fin n, αN k
                ≤ ∑ _k : Fin n, (2 * D₀) := by
                  apply Finset.sum_le_sum; intro k _
                  have hk := hα_bd k
                  have : ((αN k : ℕ) : ℤ) = αZ k + (D₀ : ℤ) := Int.toNat_of_nonneg (by linarith)
                  omega
              _ = n * (2 * D₀) := by simp
              _ = D_shift := by simp [D_shift]; ring
        have hβN_mem : βN ∈ monomialBox n D_shift := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => Finset.mem_range.mpr ?_), ?_⟩
          · have hk := hβ_bd k
            have hle : βN k ≤ 2 * D₀ := by
              have : ((βN k : ℕ) : ℤ) = βZ k + (D₀ : ℤ) := Int.toNat_of_nonneg (by linarith)
              omega
            have h2n : 2 * D₀ ≤ D_shift := by
              have : 1 * (2 * D₀) ≤ n * (2 * D₀) := Nat.mul_le_mul_right _ hn
              simp only [D_shift]; linarith
            omega
          · calc ∑ k : Fin n, βN k
                ≤ ∑ _k : Fin n, (2 * D₀) := by
                  apply Finset.sum_le_sum; intro k _
                  have hk := hβ_bd k
                  have : ((βN k : ℕ) : ℤ) = βZ k + (D₀ : ℤ) := Int.toNat_of_nonneg (by linarith)
                  omega
              _ = n * (2 * D₀) := by simp
              _ = D_shift := by simp [D_shift]; ring
        refine ⟨αN, hαN_mem, βN, hβN_mem, cols, fun j => ?_⟩
        simp only [B₀, Matrix.of_apply, hrow_eq, Pi.sub_apply]
        have h1 : ((αN (cols j) : ℕ) : ℤ) = αZ (cols j) + (D₀ : ℤ) :=
          Int.toNat_of_nonneg (by linarith [(hα_bd (cols j)).1])
        have h2 : ((βN (cols j) : ℕ) : ℤ) = βZ (cols j) + (D₀ : ℤ) :=
          Int.toNat_of_nonneg (by linarith [(hβ_bd (cols j)).1])
        have h1R : (αN (cols j) : ℝ) = (αZ (cols j) : ℝ) + (D₀ : ℝ) := by exact_mod_cast h1
        have h2R : (βN (cols j) : ℝ) = (βZ (cols j) : ℝ) + (D₀ : ℝ) := by exact_mod_cast h2
        rw [Int.cast_sub]
        linarith
      exact ⟨cosetReps, le_trans hcard_det (hHadBox hDshift_pos hρ B₀ hB₀_rows), hcov_rep⟩
    obtain ⟨C_Laur, hCLaur1, hcore⟩ :=
      toric_ml_core_box hn hMT1 BoxL M_L le_rfl hML_pos S_idxL hSidxL_ge hSmith_L d hd ε hε
    refine ⟨C_Laur, hCLaur1, ?_⟩
    intro K _ hKd Γ hΓ a s f X
    let V : Submodule ℂ (BoxL → ℂ) := Submodule.span ℂ (Set.range (fun (j : Fin s) (α : BoxL) => f j α.1))
    let s' := Module.finrank ℂ V
    have hs'_le : s' ≤ M_L := by
      have h1 := Submodule.finrank_le V
      simpa [Module.finrank_fintype_fun_eq_card, M_L] using h1
    let bV : Module.Basis (Fin s') ℂ V := Module.finBasis ℂ V
    let f' : Fin s' → (Fin n → ℤ) → ℂ := fun k α =>
      if h : α ∈ BoxL then (bV k).1 ⟨α, h⟩ else 0
    have hX_eq : X = {y : ComplexTorus n | ∀ k : Fin s', ∑ α ∈ BoxL, f' k α * (evalChar α y : ℂ) = 0} := by
      ext y
      simp only [X, evalLaurentPoly, Set.mem_ofPred_eq]
      let ev : (BoxL → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun v => ∑ α : BoxL, v α * (evalChar α.1 y : ℂ)
          map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] }
      have hev_f : ∀ j : Fin s, ev (fun α : BoxL => f j α.1) = ∑ α ∈ BoxL, f j α * (evalChar α y : ℂ) := by
        intro j
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_attach BoxL (fun α => f j α * (evalChar α y : ℂ))
      have hev_f' : ∀ k : Fin s', ev (bV k).1 = ∑ α ∈ BoxL, f' k α * (evalChar α y : ℂ) := by
        intro k
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_attach BoxL (fun α => f' k α * (evalChar α y : ℂ))]
        apply Finset.sum_congr rfl
        intro α _; simp [f', α.2]
      constructor
      · intro hf k
        rw [← hev_f' k]
        have hmem := (bV k).2
        refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => by simp [hu, hv])
          (fun c u _ hu => by simp [hu]) hmem
        rintro _ ⟨j, rfl⟩
        rw [hev_f j]; exact hf j
      · intro hf' j
        rw [← hev_f j]
        have hmem : (fun α : BoxL => f j α.1) ∈ V := Submodule.subset_span ⟨j, rfl⟩
        have hrepr := bV.sum_repr ⟨fun α : BoxL => f j α.1, hmem⟩
        have hval := congrArg (fun z : V => ev z.1) hrepr
        simp only [map_sum, map_smul, SetLike.val_smul, AddSubmonoidClass.coe_finset_sum] at hval
        rw [← hval]
        apply Finset.sum_eq_zero
        intro k _
        rw [hev_f' k, hf' k, smul_zero]
    obtain ⟨L, g, H, hgm, _, hcov, _, hall_max, _, hL_le⟩ :=
      hcore K hKd Γ hΓ a s' f' hs'_le
    rw [← hX_eq] at hgm hcov hall_max
    exact ⟨L, g, H, hall_max, fun ℓ => ⟨g ℓ, (hgm ℓ).1, ⟨1, Subgroup.one_mem _, (mul_one _).symm⟩⟩,
      hcov, hL_le⟩

end ToricUnitEquations.Proofs

