import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.Prod.Lex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import ToricUnitEquations.Defs.UnitEquations
import ToricUnitEquations.Defs.CoreEngine
import ToricUnitEquations.Defs.ToricML
import ToricUnitEquations.Proofs.AmplificationAnchors

/-!
# Proofs of Lemma 5.4 (Variable Reduction), Proposition 5.1 (Lexicographic Family Induction),
Theorem 1.1 (Main Theorem 1), Corollary 1.2 ($S$-Unit Equations), and Non-Vacuity Witnesses
-/

noncomputable section

namespace ToricUnitEquations.Proofs

open ToricUnitEquations Finset

/-! ### Multiplicative Rank Monotonicity Under Group Homomorphisms -/

/-- A surjective homomorphism `G →* H` induces a surjective `ℚ`-linear map
`QTensor G →ₗ[ℚ] QTensor H`, preserving `FiniteMultRank` and satisfying
`multRank H ≤ multRank G`. -/
lemma multRank_map_le {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (hf : Function.Surjective f) (hG : FiniteMultRank G) :
    FiniteMultRank H ∧ multRank H ≤ multRank G := by
  let fAdd : Additive G →+ Additive H := MonoidHom.toAdditive f
  let fInt : Additive G →ₗ[ℤ] Additive H := fAdd.toIntLinearMap
  have hfInt_surj : Function.Surjective fInt := hf
  let φ : QTensor G →ₗ[ℚ] QTensor H :=
    LinearMap.baseChange ℚ fInt
  have hφ_surj : Function.Surjective φ := by
    have hrange : ∀ z, z ∈ LinearMap.range φ := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul q y =>
        obtain ⟨x, rfl⟩ := hfInt_surj y
        exact ⟨q ⊗ₜ[ℤ] x, rfl⟩
      | add a b ha hb => exact add_mem ha hb
    exact LinearMap.range_eq_top.mp (eq_top_iff.mpr (fun z _ => hrange z))
  haveI : Module.Finite ℚ (QTensor G) := hG
  have hH_fin : Module.Finite ℚ (QTensor H) := Module.Finite.of_surjective φ hφ_surj
  have hrank : Module.finrank ℚ (QTensor H) ≤ Module.finrank ℚ (QTensor G) :=
    LinearMap.finrank_le_finrank_of_surjective hφ_surj
  exact ⟨hH_fin, hrank⟩

/-- Image subgroup `Γ.map f` has `FiniteMultRank` and `multRank (Γ.map f) ≤ multRank Γ`. -/
lemma multRank_subgroup_map_le {G H : Type*} [CommGroup G] [CommGroup H]
    (Γ : Subgroup G) (hΓ : FiniteMultRank Γ) (f : G →* H) :
    FiniteMultRank (Γ.map f) ∧ multRank (Γ.map f) ≤ multRank Γ := by
  let g : Γ →* Γ.map f := f.subgroupMap Γ
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [Subgroup.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact multRank_map_le g hg hΓ

/-- Product rank bound: `multRank (sUnitPowSubgroup K S n) ≤ n * multRank (sUnitSubgroup K S)`. -/
lemma multRank_pi_subgroup_le {G : Type*} [CommGroup G] (n : ℕ)
    (H : Subgroup G) (hH : FiniteMultRank H) :
    FiniteMultRank (Subgroup.pi Set.univ (fun _ : Fin n => H)) ∧
    multRank (Subgroup.pi Set.univ (fun _ : Fin n => H)) ≤ n * multRank H := by
  -- Use equivalence (Subgroup.pi univ (fun _ => H)) ≃* (Fin n → H)
  let e : (Subgroup.pi Set.univ (fun _ : Fin n => H)) ≃* (Fin n → H) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
      left_inv := fun x => by ext i; rfl
      right_inv := fun y => by ext i; rfl
      map_mul' := fun x y => by ext i; rfl }
  -- Build a surjective ℚ-linear map (Fin n → QTensor H) →ₗ[ℚ] QTensor (Fin n → H)
  -- Wait: for each i : Fin n, inclusion ι_i : H →* (Fin n → H) induces φ_i : QTensor H →ₗ[ℚ] QTensor (Fin n → H)
  -- and their sum ψ : (Fin n → QTensor H) →ₗ[ℚ] QTensor (Fin n → H) is surjective!
  let ι : Fin n → (H →* (Fin n → H)) := fun i =>
    { toFun := fun h j => if j = i then h else 1
      map_one' := by ext j; split_ifs <;> rfl
      map_mul' := fun x y => by ext j; by_cases hji : j = i <;> simp [hji] }
  let φ : Fin n → (QTensor H →ₗ[ℚ] QTensor (Fin n → H)) := fun i =>
    LinearMap.baseChange ℚ (MonoidHom.toAdditive (ι i)).toIntLinearMap
  let ψ : (Fin n → QTensor H) →ₗ[ℚ] QTensor (Fin n → H) :=
    { toFun := fun v => ∑ i : Fin n, φ i (v i)
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum] }
  have hψ_surj : Function.Surjective ψ := by
    have hrange : ∀ z, z ∈ LinearMap.range ψ := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul q y =>
        have hy_decomp : y = ∑ i : Fin n, MonoidHom.toAdditive (ι i) (Additive.ofMul (Additive.toMul y i)) := by
          apply Additive.toMul.injective
          ext j
          have hmap : ∀ (s : Finset (Fin n)) (f : Fin n → Additive (Fin n → H)),
              Additive.toMul (∑ i ∈ s, f i) = ∏ i ∈ s, Additive.toMul (f i) := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, toMul_add, ih]
          rw [hmap Finset.univ]
          have hprod : ∀ (s : Finset (Fin n)),
              (∏ i ∈ s, (ι i) (Additive.toMul y i)) j = if j ∈ s then Additive.toMul y j else 1 := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              simp only [Finset.prod_cons, Finset.mem_cons, Pi.mul_apply, ih, ι, MonoidHom.coe_mk,
                OneHom.coe_mk]
              by_cases hja : j = a
              · subst hja; simp [ha]
              · simp [hja]
          have h1 := hprod Finset.univ
          simp only [Finset.mem_univ, ite_true] at h1
          exact congrArg Subtype.val h1.symm
        refine ⟨fun i => q ⊗ₜ[ℤ] (Additive.ofMul (Additive.toMul y i)), ?_⟩
        have hψ_eq : ψ (fun i => q ⊗ₜ[ℤ] (Additive.ofMul (Additive.toMul y i))) =
            ∑ i : Fin n, q ⊗ₜ[ℤ] (MonoidHom.toAdditive (ι i) (Additive.ofMul (Additive.toMul y i))) := by
          simp [ψ, φ]
        rw [hψ_eq, ← TensorProduct.tmul_sum, ← hy_decomp]
      | add a b ha hb => exact add_mem ha hb
    exact LinearMap.range_eq_top.mp (eq_top_iff.mpr (fun z _ => hrange z))
  haveI : Module.Finite ℚ (QTensor H) := hH
  have hfin_pow : FiniteMultRank (Fin n → H) := Module.Finite.of_surjective ψ hψ_surj
  have hrank_pow : multRank (Fin n → H) ≤ n * multRank H := by
    have h1 := LinearMap.finrank_le_finrank_of_surjective hψ_surj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  obtain ⟨hfin_pi, hrank_pi⟩ := multRank_map_le e.symm.toMonoidHom e.symm.surjective hfin_pow
  exact ⟨hfin_pi, le_trans hrank_pi hrank_pow⟩

/-! ### Helper: Bijection Between `unitSolSet Γ a` and `cosetSolSet Γ a` -/

lemma unitSolSet_equiv_cosetSolSet {K : Type*} [Field K] {n : ℕ}
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ) :
    Set.BijOn (fun x : Fin n → Kˣ => a * x) (unitSolSet Γ a) (cosetSolSet Γ a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hxΓ, hxsol, hxnd⟩
    refine ⟨⟨x, hxΓ, rfl⟩, ?_, ?_⟩
    · simpa [IsUnitSol] using hxsol
    · intro I hIne hInu
      simpa [IsNonDegenerate] using hxnd I hIne hInu
  · intro x₁ _ x₂ _ h
    exact mul_left_cancel h
  · rintro y ⟨⟨x, hxΓ, rfl⟩, hysol, hynd⟩
    refine ⟨x, ⟨hxΓ, ?_, ?_⟩, rfl⟩
    · simpa [IsUnitSol] using hysol
    · intro I hIne hInu
      simpa [IsNonDegenerate] using hynd I hIne hInu

lemma unitSolSet_ncard_eq_cosetSolSet {K : Type*} [Field K] {n : ℕ}
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ) :
    ((unitSolSet Γ a).Finite ↔ (cosetSolSet Γ a).Finite) ∧
    (unitSolSet Γ a).ncard = (cosetSolSet Γ a).ncard := by
  have hbij := unitSolSet_equiv_cosetSolSet Γ a
  refine ⟨⟨fun h => h.image _ |>.subset (by rintro y hy; exact hbij.surjOn hy),
    fun h => Set.Finite.of_finite_image (h.subset hbij.mapsTo.image_subset) hbij.injOn⟩, ?_⟩
  exact (Set.ncard_image_of_injective _ (mul_right_injective a)).symm.trans
    (congrArg Set.ncard hbij.image_eq)

/-- Unconditional base case `ℳ(1)`: a 1-variable unit equation `a_1 x_1 = 1`
has at most 1 solution, so `UnitEquationBound 1` holds with `C = 1`. -/
theorem unitEquationBound_one : UnitEquationBound 1 := by
  intro d _ ε hε
  refine ⟨1, le_rfl, ?_⟩
  intro K _ _ _ Γ _ a
  have hsub : unitSolSet Γ a ⊆ {a⁻¹} := by
    rintro x ⟨_, hsol, _⟩
    simp only [Set.mem_singleton_iff]
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h1 : (a 0 : K) * (x 0 : K) = 1 := by simpa [IsUnitSol] using hsol
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h1
  have hfin : (unitSolSet Γ a).Finite := (Set.finite_singleton (a⁻¹)).subset hsub
  have hcard : (unitSolSet Γ a).ncard ≤ 1 := by
    calc (unitSolSet Γ a).ncard ≤ ({a⁻¹} : Set (Fin 1 → Kˣ)).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  refine ⟨hfin, ?_⟩
  have hcardR : ((unitSolSet Γ a).ncard : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hexp : 1 ≤ Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
    rw [Real.one_le_exp_iff]
    positivity
  linarith

/-! ### Lemma 5.4 (Variable Reduction Under an Extra Linear Relation) -/

/-- Helper: given a nonzero vector `ν : Fin n → L` over a field extension `L/K`, there exists
a `K`-linear functional `φ : L →ₗ[K] K` such that `fun j => φ (ν j)` is nonzero. -/
private lemma exists_K_linear_projection {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (ν : Fin n → L) (hν : ∃ j, ν j ≠ 0) :
    ∃ (lam : Fin n → K), (∃ j, lam j ≠ 0) ∧
      ∀ (x : Fin n → K), (∑ j : Fin n, ν j * algebraMap K L (x j) = 0) →
        ∑ j : Fin n, lam j * x j = 0 := by
  obtain ⟨j₀, hj₀⟩ := hν
  -- Use a K-basis of L (Module.Basis.ofVectorSpace K L) and take the coordinate functional
  -- at an index where ν j₀ is nonzero!
  let b := Module.Basis.ofVectorSpace K L
  have hcoord_ne : b.repr (ν j₀) ≠ 0 := by
    intro h0
    exact hj₀ (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (ν j₀) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hcoord_ne
    ext idx
    exact hall idx
  let φ : L →ₗ[K] K := (Finsupp.lapply idx).comp b.repr.toLinearMap
  refine ⟨fun j => φ (ν j), ⟨j₀, hidx⟩, ?_⟩
  intro x hsum
  have hmap := congrArg φ hsum
  simp only [map_zero, map_sum] at hmap
  have hterm : ∀ j : Fin n, φ (ν j * algebraMap K L (x j)) = φ (ν j) * x j := by
    intro j
    have hsm : ν j * algebraMap K L (x j) = x j • ν j := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsm, map_smul, smul_eq_mul, mul_comm]
  simp_rw [hterm] at hmap
  exact hmap

/-- **Lemma 5.4:** Variable reduction under an extra linear relation. -/
theorem lemma_5_4_variable_reduction_proved
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {ε : ℚ} (hε : 0 < ε)
    (C_eq : ℕ → ℝ) (hC_ge : ∀ m, 1 ≤ m → m ≤ n - 1 → 1 ≤ C_eq m)
    (hM_lower : ∀ m, 1 ≤ m → m ≤ n - 1 →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin m → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin m → Kˣ),
            (unitSolSet Γ a).Finite ∧
            ((unitSolSet Γ a).ncard : ℝ) ≤
              C_eq m * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)))
    {K : Type} [Field K] [NumberField K] (hKd : Module.finrank ℚ K ≤ d)
    {L : Type*} [Field L] [Algebra K L]
    (Γ : Subgroup (Fin n → Kˣ)) (hΓ : FiniteMultRank Γ)
    (a : Fin n → Kˣ) (S : Finset (Fin n → Kˣ))
    (hS : ∀ y ∈ S, y ∈ cosetSolSet Γ a)
    (μ : Fin (n + 1) → L) (hμ_nontriv : ¬ ∃ c : L, ∀ j, μ j = c)
    (hrel : ∀ y ∈ S,
      μ 0 * (-1 : L) + ∑ j : Fin n, μ j.succ * (algebraMap K L (y j : K)) = 0) :
    (S.card : ℝ) ≤
      (∑ s ∈ Finset.Icc 2 n,
        (Nat.choose n s : ℝ) * C_eq (s - 1) * C_eq (n - s + 1)) *
        Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
  classical
  -- Step 1: Subtract μ 0 * (-1 + ∑ y_j = 0) to get ∑ ν_j y_j = 0 with ν ≠ 0.
  let ν : Fin n → L := fun j => μ j.succ - μ 0
  have hν_ne : ∃ j, ν j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hμ_nontriv
    refine ⟨μ 0, fun i => ?_⟩
    refine Fin.cases rfl (fun j => sub_eq_zero.mp (hall j)) i
  have hν_rel : ∀ y ∈ S, ∑ j : Fin n, ν j * algebraMap K L (y j : K) = 0 := by
    intro y hy
    have hsol : ∑ j : Fin n, (y j : K) = 1 := by
      have := (hS y hy).2.1
      simpa [IsUnitSol] using this
    have hsolL : ∑ j : Fin n, algebraMap K L (y j : K) = 1 := by
      rw [← map_sum, hsol, map_one]
    have h1 := hrel y hy
    have h2 : ∑ j : Fin n, (μ j.succ - μ 0) * algebraMap K L (y j : K) =
        (∑ j : Fin n, μ j.succ * algebraMap K L (y j : K)) -
        μ 0 * (∑ j : Fin n, algebraMap K L (y j : K)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h2, hsolL, mul_one]
    linear_combination h1
  -- Project ν to a nonzero K-tuple lam : Fin n → K
  obtain ⟨lam, hlam_ne, hlam_proj⟩ := exists_K_linear_projection (K := K) ν hν_ne
  have hlam_rel : ∀ y ∈ S, ∑ j : Fin n, lam j * (y j : K) = 0 :=
    fun y hy => hlam_proj (fun j => (y j : K)) (hν_rel y hy)
  -- Step 2: For each y ∈ S, choose a minimal nonempty subset I ⊆ supp(lam) with ∑_{j ∈ I} lam_j y_j = 0.
  let suppLam : Finset (Fin n) := Finset.univ.filter (fun j => lam j ≠ 0)
  have hsupp_ne : suppLam.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hlam_ne
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  have hmin_exists : ∀ y ∈ S, ∃ I : Finset (Fin n),
      I ⊆ suppLam ∧ 2 ≤ I.card ∧
      (∑ j ∈ I, lam j * (y j : K) = 0) ∧
      (∀ J : Finset (Fin n), J ⊂ I → J.Nonempty → ∑ j ∈ J, lam j * (y j : K) ≠ 0) := by
    intro y hy
    let good : Finset (Finset (Fin n)) :=
      suppLam.powerset.filter (fun I => I.Nonempty ∧ ∑ j ∈ I, lam j * (y j : K) = 0)
    have hgood_ne : good.Nonempty := by
      refine ⟨suppLam, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hsupp_ne, ?_⟩⟩
      have hfull := hlam_rel y hy
      rw [← hfull]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hjnot
      simp only [suppLam, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
      simp [hjnot]
    obtain ⟨I, hIgood, hImin⟩ := Finset.exists_min_image good Finset.card hgood_ne
    simp only [good, Finset.mem_filter, Finset.mem_powerset] at hIgood
    obtain ⟨hIsub, hIne, hIsum⟩ := hIgood
    have hI2 : 2 ≤ I.card := by
      by_contra hlt
      have h1 : I.card = 1 := by
        have := Finset.card_pos.mpr hIne
        omega
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.sum_singleton] at hIsum
      have hlj : lam j ≠ 0 := (Finset.mem_filter.mp (hIsub (Finset.mem_singleton_self j))).2
      have hyj : (y j : K) ≠ 0 := Units.ne_zero (y j)
      exact mul_ne_zero hlj hyj hIsum
    refine ⟨I, hIsub, hI2, hIsum, ?_⟩
    intro J hJI hJne hJsum
    have hJgood : J ∈ good := by
      simp only [good, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Subset.trans hJI.le hIsub, hJne, hJsum⟩
    have hle := hImin J hJgood
    have hlt := Finset.card_lt_card hJI
    omega
  -- Define S_I for each subset I ⊆ suppLam with 2 ≤ I.card
  let candI : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => I ⊆ suppLam ∧ 2 ≤ I.card)
  let bucket : Finset (Fin n) → Finset (Fin n → Kˣ) := fun I =>
    S.filter (fun y => (∑ j ∈ I, lam j * (y j : K) = 0) ∧
      (∀ J : Finset (Fin n), J ⊂ I → J.Nonempty → ∑ j ∈ J, lam j * (y j : K) ≠ 0))
  have hScov : S ⊆ candI.biUnion bucket := by
    intro y hy
    obtain ⟨I, hIsub, hI2, hIsum, hImin⟩ := hmin_exists y hy
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIsub, hI2⟩,
      Finset.mem_filter.mpr ⟨hy, hIsum, hImin⟩⟩
  -- Step 3: Bound (bucket I).card for each fixed I ∈ candI with s = I.card ∈ [2, n].
  have hbucket_bound : ∀ I ∈ candI,
      ((bucket I).card : ℝ) ≤
        C_eq (I.card - 1) * C_eq (n - I.card + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
    intro I hI
    simp only [candI, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    obtain ⟨hIsub, hI2⟩ := hI
    set s := I.card with hs_def
    have hs_le : s ≤ n := by
      calc s = I.card := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
        _ = n := Fintype.card_fin n
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀I⟩ := hIne
    have hlj₀_ne : lam j₀ ≠ 0 := (Finset.mem_filter.mp (hIsub hj₀I)).2
    let I' : Finset (Fin n) := I.erase j₀
    have hI'_card : I'.card = s - 1 := by rw [Finset.card_erase_of_mem hj₀I]
    let e₁ : Fin (s - 1) ≃ I' := (Fintype.equivFinOfCardEq (by simp [hI'_card])).symm
    -- Ratio homomorphism φ₁ : (Fin n → Kˣ) →* (Fin (s - 1) → Kˣ), x ↦ (x (e₁ k) / x j₀)
    let φ₁ : (Fin n → Kˣ) →* (Fin (s - 1) → Kˣ) :=
      { toFun := fun x k => x (e₁ k).1 / x j₀
        map_one' := by ext k; simp
        map_mul' := fun x y => by ext k; simp [div_eq_mul_inv, mul_inv]; ring }
    let Γ₁ : Subgroup (Fin (s - 1) → Kˣ) := Γ.map φ₁
    obtain ⟨hΓ₁_fin, hΓ₁_rank⟩ := multRank_subgroup_map_le Γ hΓ φ₁
    -- Coefficients a₁ k = -(lam (e₁ k) / lam j₀) * (a (e₁ k) / a j₀)
    have hlam_unit : ∀ j ∈ I, lam j ≠ 0 := fun j hj => (Finset.mem_filter.mp (hIsub hj)).2
    let lamU : (j : Fin n) → j ∈ I → Kˣ := fun j hj => Units.mk0 (lam j) (hlam_unit j hj)
    let a₁ : Fin (s - 1) → Kˣ := fun k =>
      -(lamU (e₁ k).1 (Finset.mem_of_mem_erase (e₁ k).2) / lamU j₀ hj₀I) * (a (e₁ k).1 / a j₀)
    -- Every y ∈ bucket I gives a non-degenerate solution φ₁(g) ∈ unitSolSet Γ₁ a₁
    -- (equivalently φ₁(y) lies in a₁_coset := ...; map y ↦ φ₁(y) is in (φ₁ a) * unitSolSet Γ₁ a₁).
    let ratioImg : Finset (Fin (s - 1) → Kˣ) := (bucket I).image φ₁
    have hratio_card : (ratioImg.card : ℝ) ≤
        C_eq (s - 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
      -- Map ratioImg injectively into unitSolSet Γ₁ a₁ via r ↦ (φ₁ a)⁻¹ * r
      have hmaps : ∀ r ∈ ratioImg, (φ₁ a)⁻¹ * r ∈ unitSolSet Γ₁ a₁ := by
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨y, hyb, rfl⟩ := hr
        simp only [bucket, Finset.mem_filter] at hyb
        obtain ⟨hyS, hySum, hyMin⟩ := hyb
        obtain ⟨⟨g, hgΓ, hgy⟩, _, _⟩ := hS y hyS
        have hinv : (φ₁ a)⁻¹ * φ₁ y = φ₁ g := by
          rw [← hgy, map_mul, inv_mul_cancel_left]
        refine ⟨hinv ▸ Subgroup.mem_map_of_mem φ₁ hgΓ, ?_, ?_⟩
        · -- Unit equation: ∑ k, a₁ k * ((φ₁ a)⁻¹ * φ₁ y) k = 1
          change ∑ k : Fin (s - 1), (a₁ k : K) * (((φ₁ a)⁻¹ * φ₁ y) k : K) = 1
          have hterm : ∀ k : Fin (s - 1),
              (a₁ k : K) * (((φ₁ a)⁻¹ * φ₁ y) k : K) =
              -(lam (e₁ k).1 * (y (e₁ k).1 : K)) / (lam j₀ * (y j₀ : K)) := by
            intro k
            have h1 : (((φ₁ a)⁻¹ * φ₁ y) k : K) =
                ((a j₀ : K) / (a (e₁ k).1 : K)) * ((y (e₁ k).1 : K) / (y j₀ : K)) := by
              simp only [φ₁, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.inv_apply,
                Units.val_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
              field_simp
            have h2 : (a₁ k : K) =
                -(lam (e₁ k).1 / lam j₀) * ((a (e₁ k).1 : K) / (a j₀ : K)) := by
              simp [a₁, lamU, div_eq_mul_inv]
            rw [h1, h2]
            have ha0 : (a j₀ : K) ≠ 0 := Units.ne_zero _
            have hak : (a (e₁ k).1 : K) ≠ 0 := Units.ne_zero _
            have hly0 : (y j₀ : K) ≠ 0 := Units.ne_zero _
            field_simp
          simp_rw [hterm]
          rw [← Finset.sum_div]
          have hsum_e₁ : ∑ k : Fin (s - 1), -(lam (e₁ k).1 * (y (e₁ k).1 : K)) =
              lam j₀ * (y j₀ : K) := by
            rw [Finset.sum_neg_distrib]
            have hbij : ∑ k : Fin (s - 1), lam (e₁ k).1 * (y (e₁ k).1 : K) =
                ∑ j ∈ I', lam j * (y j : K) := by
              rw [← Finset.sum_attach I' (fun j => lam j * (y j : K))]
              exact Fintype.sum_equiv e₁ _ _ (fun _ => rfl)
            rw [hbij]
            have hadd := Finset.add_sum_erase I (fun j => lam j * (y j : K)) hj₀I
            change lam j₀ * (y j₀ : K) + ∑ j ∈ I', lam j * (y j : K) = ∑ j ∈ I, lam j * (y j : K) at hadd
            rw [hySum] at hadd
            linear_combination -hadd
          rw [hsum_e₁]
          exact div_self (mul_ne_zero hlj₀_ne (Units.ne_zero _))
        · -- Non-degeneracy from minimality of I
          intro J hJne hJnu hJ0
          let Jsub : Finset (Fin n) := J.image (fun k => (e₁ k).1)
          have hJsub_ne : Jsub.Nonempty := hJne.image _
          have hJsub_ss : Jsub ⊂ I := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro j hj
              rw [Finset.mem_image] at hj
              obtain ⟨k, _, rfl⟩ := hj
              exact Finset.mem_of_mem_erase (e₁ k).2
            · intro heq
              have hj₀_in : j₀ ∈ Jsub := heq ▸ hj₀I
              rw [Finset.mem_image] at hj₀_in
              obtain ⟨k, _, hk⟩ := hj₀_in
              exact Finset.ne_of_mem_erase (e₁ k).2 hk
          apply hyMin Jsub hJsub_ss hJsub_ne
          have hterm : ∀ k : Fin (s - 1),
              (a₁ k : K) * (((φ₁ a)⁻¹ * φ₁ y) k : K) =
              -(lam (e₁ k).1 * (y (e₁ k).1 : K)) / (lam j₀ * (y j₀ : K)) := by
            intro k
            have h1 : (((φ₁ a)⁻¹ * φ₁ y) k : K) =
                ((a j₀ : K) / (a (e₁ k).1 : K)) * ((y (e₁ k).1 : K) / (y j₀ : K)) := by
              simp only [φ₁, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.inv_apply,
                Units.val_mul, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
              field_simp
            have h2 : (a₁ k : K) =
                -(lam (e₁ k).1 / lam j₀) * ((a (e₁ k).1 : K) / (a j₀ : K)) := by
              simp [a₁, lamU, div_eq_mul_inv]
            rw [h1, h2]
            have ha0 : (a j₀ : K) ≠ 0 := Units.ne_zero _
            have hak : (a (e₁ k).1 : K) ≠ 0 := Units.ne_zero _
            have hly0 : (y j₀ : K) ≠ 0 := Units.ne_zero _
            field_simp
          simp_rw [hterm] at hJ0
          rw [← Finset.sum_div, div_eq_zero_iff] at hJ0
          rcases hJ0 with hnum | hden
          · rw [Finset.sum_neg_distrib, neg_eq_zero] at hnum
            have hsum_eq : ∑ j ∈ Jsub, lam j * (y j : K) =
                ∑ k ∈ J, lam (e₁ k).1 * (y (e₁ k).1 : K) := by
              rw [Finset.sum_image]
              intro k₁ _ k₂ _ heq
              exact e₁.injective (Subtype.ext heq)
            rw [hsum_eq]; exact hnum
          · exact absurd hden (mul_ne_zero hlj₀_ne (Units.ne_zero _))
      obtain ⟨hfin₁, hcard₁⟩ := hM_lower (s - 1) (by omega) (by omega) K hKd Γ₁ hΓ₁_fin a₁
      have hcard_le : ratioImg.card ≤ (unitSolSet Γ₁ a₁).ncard := by
        have hsub : (ratioImg.image (fun r => (φ₁ a)⁻¹ * r) : Set (Fin (s - 1) → Kˣ)) ⊆ unitSolSet Γ₁ a₁ := by
          intro z hz
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
          obtain ⟨r, hr, rfl⟩ := hz
          exact hmaps r hr
        have hinj : Function.Injective (fun r : Fin (s - 1) → Kˣ => (φ₁ a)⁻¹ * r) :=
          mul_right_injective _
        calc ratioImg.card
            = (ratioImg.image (fun r => (φ₁ a)⁻¹ * r)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ = ((ratioImg.image (fun r => (φ₁ a)⁻¹ * r) : Finset _) : Set _).ncard :=
              (Set.ncard_coe_finset _).symm
          _ ≤ (unitSolSet Γ₁ a₁).ncard := Set.ncard_le_ncard hsub hfin₁
      have hcard_leR : (ratioImg.card : ℝ) ≤ ((unitSolSet Γ₁ a₁).ncard : ℝ) := by exact_mod_cast hcard_le
      have hexp_le : Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ₁ : ℝ)) ≤
          Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hε2 : (0 : ℝ) ≤ ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ ε / 2)
        have hrle : (multRank Γ₁ : ℝ) ≤ (multRank Γ : ℝ) := Nat.cast_le.mpr hΓ₁_rank
        exact mul_le_mul_of_nonneg_left hrle hε2
      have hCpos : 0 ≤ C_eq (s - 1) := by linarith [hC_ge (s - 1) (by omega) (by omega)]
      exact le_trans hcard_leR (le_trans hcard₁ (mul_le_mul_of_nonneg_left hexp_le hCpos))
    -- Step 4: For each fixed ratio tuple ρ ∈ ratioImg, bound the fiber {y ∈ bucket I : φ₁ y = ρ}
    -- by C_eq (n - s + 1) * exp((ε / 2) * multRank Γ) using the collapsed (n - s + 1)-variable equation!
    have hfiber_card : ∀ ρ ∈ ratioImg,
        (((bucket I).filter (fun y => φ₁ y = ρ)).card : ℝ) ≤
          C_eq (n - s + 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
      intro ρ hρ
      rw [Finset.mem_image] at hρ
      obtain ⟨y₀, hy₀b, rfl⟩ := hρ
      -- Compute c_I := 1 + ∑ k, (φ₁ y₀ k : K) = (∑ j ∈ I, y₀ j) / y₀ j₀ ≠ 0
      have hcI_ne : (1 : K) + ∑ k : Fin (s - 1), (φ₁ y₀ k : K) ≠ 0 := by
        have hsumI : ((1 : K) + ∑ k : Fin (s - 1), (φ₁ y₀ k : K)) * (y₀ j₀ : K) =
            ∑ j ∈ I, (y₀ j : K) := by
          rw [add_mul, one_mul, Finset.sum_mul]
          have hterm : ∀ k : Fin (s - 1), (φ₁ y₀ k : K) * (y₀ j₀ : K) = (y₀ (e₁ k).1 : K) := by
            intro k
            simp [φ₁, div_eq_mul_inv]
          simp_rw [hterm]
          have hbij : ∑ k : Fin (s - 1), (y₀ (e₁ k).1 : K) = ∑ j ∈ I', (y₀ j : K) := by
            rw [← Finset.sum_attach I' (fun j => (y₀ j : K))]
            exact Fintype.sum_equiv e₁ _ _ (fun _ => rfl)
          rw [hbij]
          exact Finset.add_sum_erase I (fun j => (y₀ j : K)) hj₀I
        intro h0
        rw [h0, zero_mul] at hsumI
        have hy₀S := (Finset.mem_filter.mp hy₀b).1
        obtain ⟨_, hy₀sol, hy₀nd⟩ := hS y₀ hy₀S
        by_cases hIu : I = Finset.univ
        · subst hIu
          have : (∑ j : Fin n, (y₀ j : K)) = 1 := by simpa [IsUnitSol] using hy₀sol
          exact one_ne_zero (this.symm.trans hsumI.symm)
        · exact hy₀nd I (⟨j₀, hj₀I⟩) hIu (by simpa using hsumI.symm)
      let cIU : Kˣ := Units.mk0 ((1 : K) + ∑ k : Fin (s - 1), (φ₁ y₀ k : K)) hcI_ne
      -- Coordinates for collapsed equation: Fin (n - s + 1) ≃ insert j₀ (Finset.univ \ I)
      let Jc : Finset (Fin n) := insert j₀ (Finset.univ \ I)
      have hj₀_notin : j₀ ∉ Finset.univ \ I := by simp [hj₀I]
      have hJc_card : Jc.card = n - s + 1 := by
        have hsdiff : (Finset.univ \ I).card + I.card = n := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
          simpa [Fintype.card_fin] using this
        rw [Finset.card_insert_of_notMem hj₀_notin]
        omega
      let e₂ : Fin (n - s + 1) ≃ Jc := (Fintype.equivFinOfCardEq (by simp [hJc_card])).symm
      -- Coordinate projection homomorphism φ₂ : (Fin n → Kˣ) →* (Fin (n - s + 1) → Kˣ)
      let φ₂ : (Fin n → Kˣ) →* (Fin (n - s + 1) → Kˣ) :=
        { toFun := fun x k => x (e₂ k).1
          map_one' := by ext k; rfl
          map_mul' := fun x y => by ext k; rfl }
      let Γ₂ : Subgroup (Fin (n - s + 1) → Kˣ) := Γ.map φ₂
      obtain ⟨hΓ₂_fin, hΓ₂_rank⟩ := multRank_subgroup_map_le Γ hΓ φ₂
      let coeff₂ : Fin (n - s + 1) → Kˣ := fun k => if (e₂ k).1 = j₀ then cIU else 1
      let a₂ : Fin (n - s + 1) → Kˣ := fun k => coeff₂ k * a (e₂ k).1
      -- Show map y ↦ (φ₂ a)⁻¹ * φ₂ y is injective on the fiber and lands in unitSolSet Γ₂ a₂
      let fib := (bucket I).filter (fun y => φ₁ y = φ₁ y₀)
      have hfib_inj : Set.InjOn (fun y => (φ₂ a)⁻¹ * φ₂ y) (fib : Set (Fin n → Kˣ)) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hφ₂ : φ₂ y₁ = φ₂ y₂ := mul_left_cancel heq
        have hφ₁₁ : φ₁ y₁ = φ₁ y₀ := (Finset.mem_filter.mp hy₁).2
        have hφ₁₂ : φ₁ y₂ = φ₁ y₀ := (Finset.mem_filter.mp hy₂).2
        have hj₀_eq : y₁ j₀ = y₂ j₀ := by
          have hmem : j₀ ∈ Jc := Finset.mem_insert_self _ _
          have := congrFun hφ₂ (e₂.symm ⟨j₀, hmem⟩)
          simpa [φ₂] using this
        ext j
        by_cases hjI : j ∈ I
        · by_cases hjj₀ : j = j₀
          · rw [hjj₀, hj₀_eq]
          · have hjI' : j ∈ I' := Finset.mem_erase.mpr ⟨hjj₀, hjI⟩
            have h1 := congrFun (hφ₁₁.trans hφ₁₂.symm) (e₁.symm ⟨j, hjI'⟩)
            simp only [φ₁, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.apply_symm_apply] at h1
            rw [hj₀_eq, div_eq_mul_inv, div_eq_mul_inv] at h1
            have h2 : y₁ j = y₂ j := mul_right_cancel h1
            exact congrArg Units.val h2
        · have hmem : j ∈ Jc := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjI⟩)
          have h1 := congrFun hφ₂ (e₂.symm ⟨j, hmem⟩)
          simp only [φ₂, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.apply_symm_apply] at h1
          exact congrArg Units.val h1
      have hfib_maps : ∀ y ∈ fib, (φ₂ a)⁻¹ * φ₂ y ∈ unitSolSet Γ₂ a₂ := by
        intro y hy
        simp only [fib, Finset.mem_filter] at hy
        obtain ⟨hyb, hφ₁y⟩ := hy
        have hyS := (Finset.mem_filter.mp hyb).1
        obtain ⟨⟨g, hgΓ, hgy⟩, hysol, hynd⟩ := hS y hyS
        have hinv : (φ₂ a)⁻¹ * φ₂ y = φ₂ g := by
          rw [← hgy, map_mul, inv_mul_cancel_left]
        -- Helper: coeff₂ k * y (e₂ k) = (if e₂ k = j₀ then ∑ j ∈ I, y j else y (e₂ k))
        have hterm_val : ∀ k : Fin (n - s + 1),
            (a₂ k : K) * (((φ₂ a)⁻¹ * φ₂ y) k : K) =
            if (e₂ k).1 = j₀ then ∑ j ∈ I, (y j : K) else (y (e₂ k).1 : K) := by
          intro k
          have hmul : (a₂ k : K) * (((φ₂ a)⁻¹ * φ₂ y) k : K) = (coeff₂ k : K) * (y (e₂ k).1 : K) := by
            simp [a₂, φ₂]
            have ha0 : (a (e₂ k).1 : K) ≠ 0 := Units.ne_zero _
            field_simp
          rw [hmul]
          simp only [coeff₂]
          split_ifs with hkj
          · rw [hkj]
            simp only [cIU, Units.val_mk0, add_mul, one_mul, Finset.sum_mul]
            have hr : ∀ m : Fin (s - 1), (φ₁ y₀ m : K) * (y j₀ : K) = (y (e₁ m).1 : K) := by
              intro m
              have h1 := congrFun hφ₁y m
              have h2 : (φ₁ y₀ m : K) = (φ₁ y m : K) := (congrArg Units.val h1).symm
              rw [h2]
              simp [φ₁, div_eq_mul_inv]
            simp_rw [hr]
            have hbij : ∑ m : Fin (s - 1), (y (e₁ m).1 : K) = ∑ j ∈ I', (y j : K) := by
              rw [← Finset.sum_attach I' (fun j => (y j : K))]
              exact Fintype.sum_equiv e₁ _ _ (fun _ => rfl)
            rw [hbij]
            exact Finset.add_sum_erase I (fun j => (y j : K)) hj₀I
          · simp
        refine ⟨hinv ▸ Subgroup.mem_map_of_mem φ₂ hgΓ, ?_, ?_⟩
        · change ∑ k : Fin (n - s + 1), (a₂ k : K) * (((φ₂ a)⁻¹ * φ₂ y) k : K) = 1
          simp_rw [hterm_val]
          have hbij : ∑ k : Fin (n - s + 1), (if (e₂ k).1 = j₀ then ∑ j ∈ I, (y j : K) else (y (e₂ k).1 : K)) =
              ∑ j ∈ Jc, (if j = j₀ then ∑ i ∈ I, (y i : K) else (y j : K)) := by
            rw [← Finset.sum_attach Jc (fun j => if j = j₀ then ∑ i ∈ I, (y i : K) else (y j : K))]
            exact Fintype.sum_equiv e₂ _ _ (fun _ => rfl)
          rw [hbij, Finset.sum_insert hj₀_notin, if_pos rfl]
          have hrest : ∑ j ∈ Finset.univ \ I, (if j = j₀ then ∑ i ∈ I, (y i : K) else (y j : K)) =
              ∑ j ∈ Finset.univ \ I, (y j : K) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [if_neg (fun h => by subst h; exact hj₀_notin hj)]
          rw [hrest, add_comm, Finset.sum_sdiff (Finset.subset_univ I)]
          simpa [IsUnitSol] using hysol
        · -- Non-degeneracy of collapsed equation from non-degeneracy of y
          intro J hJne hJnu hJ0
          simp_rw [hterm_val] at hJ0
          let Jmap : Finset (Fin n) := J.image (fun k => (e₂ k).1)
          let Lift : Finset (Fin n) := if j₀ ∈ Jmap then I ∪ (Jmap.erase j₀) else Jmap
          have hLift_ne : Lift.Nonempty := by
            simp only [Lift]
            split_ifs
            · exact ⟨j₀, Finset.mem_union_left _ hj₀I⟩
            · exact hJne.image _
          have hLift_nu : Lift ≠ Finset.univ := by
            intro htop
            apply hJnu
            rw [Finset.eq_univ_iff_forall]
            intro k
            by_cases hkj : (e₂ k).1 = j₀
            · by_cases hj₀m : j₀ ∈ Jmap
              · rw [Finset.mem_image] at hj₀m
                obtain ⟨k', hk'J, hk'eq⟩ := hj₀m
                have : k = k' := e₂.injective (Subtype.ext (hkj.trans hk'eq.symm))
                exact this ▸ hk'J
              · -- If j₀ ∉ Jmap, then Lift = Jmap cannot contain j₀, contradicting Lift = univ!
                exfalso
                have : j₀ ∈ Lift := htop ▸ Finset.mem_univ j₀
                simp only [Lift, if_neg hj₀m] at this
                exact hj₀m this
            · have hk_notI : (e₂ k).1 ∉ I := by
                have hmem := (e₂ k).2
                simp only [Jc, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
                rcases hmem with h | h
                · exact absurd h hkj
                · exact h
              have hk_in : (e₂ k).1 ∈ Lift := htop ▸ Finset.mem_univ _
              have hk_in_Jmap : (e₂ k).1 ∈ Jmap := by
                simp only [Lift] at hk_in
                split_ifs at hk_in with hj₀m
                · rw [Finset.mem_union] at hk_in
                  rcases hk_in with hIin | hEr
                  · exact absurd hIin hk_notI
                  · exact Finset.mem_of_mem_erase hEr
                · exact hk_in
              rw [Finset.mem_image] at hk_in_Jmap
              obtain ⟨k', hk'J, hk'eq⟩ := hk_in_Jmap
              have : k = k' := e₂.injective (Subtype.ext hk'eq.symm)
              exact this ▸ hk'J
          have hLift_sum : ∑ j ∈ Lift, (y j : K) = 0 := by
            have hJ0' : ∑ j ∈ Jmap, (if j = j₀ then ∑ i ∈ I, (y i : K) else (y j : K)) = 0 := by
              rw [Finset.sum_image]
              · exact hJ0
              · intro k₁ _ k₂ _ heq
                exact e₂.injective (Subtype.ext heq)
            simp only [Lift]
            split_ifs with hj₀m
            · have hdisj : Disjoint I (Jmap.erase j₀) := by
                rw [Finset.disjoint_left]
                intro x hxI hxEr
                have hxne : x ≠ j₀ := Finset.ne_of_mem_erase hxEr
                have hxJm : x ∈ Jmap := Finset.mem_of_mem_erase hxEr
                rw [Finset.mem_image] at hxJm
                obtain ⟨k, _, rfl⟩ := hxJm
                have hkmem := (e₂ k).2
                simp only [Jc, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and] at hkmem
                rcases hkmem with h | h
                · exact hxne h
                · exact h hxI
              rw [Finset.sum_union hdisj]
              rw [← Finset.add_sum_erase _ _ hj₀m, if_pos rfl] at hJ0'
              have her : ∑ j ∈ Jmap.erase j₀, (if j = j₀ then ∑ i ∈ I, (y i : K) else (y j : K)) =
                  ∑ j ∈ Jmap.erase j₀, (y j : K) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [if_neg (Finset.ne_of_mem_erase hj)]
              rwa [her] at hJ0'
            · have hno : ∑ j ∈ Jmap, (if j = j₀ then ∑ i ∈ I, (y i : K) else (y j : K)) =
                  ∑ j ∈ Jmap, (y j : K) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [if_neg (fun h => by subst h; exact hj₀m hj)]
              rwa [hno] at hJ0'
          exact hynd Lift hLift_ne hLift_nu (by simpa using hLift_sum)
      obtain ⟨hfin₂, hcard₂⟩ := hM_lower (n - s + 1) (by omega) (by omega) K hKd Γ₂ hΓ₂_fin a₂
      have hcard_le : fib.card ≤ (unitSolSet Γ₂ a₂).ncard := by
        have hsub : (fib.image (fun y => (φ₂ a)⁻¹ * φ₂ y) : Set (Fin (n - s + 1) → Kˣ)) ⊆ unitSolSet Γ₂ a₂ := by
          intro z hz
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          exact hfib_maps y hy
        calc fib.card
            = (fib.image (fun y => (φ₂ a)⁻¹ * φ₂ y)).card :=
              (Finset.card_image_of_injOn hfib_inj).symm
          _ = ((fib.image (fun y => (φ₂ a)⁻¹ * φ₂ y) : Finset _) : Set _).ncard :=
              (Set.ncard_coe_finset _).symm
          _ ≤ (unitSolSet Γ₂ a₂).ncard := Set.ncard_le_ncard hsub hfin₂
      have hcard_leR : (fib.card : ℝ) ≤ ((unitSolSet Γ₂ a₂).ncard : ℝ) := by exact_mod_cast hcard_le
      have hexp_le : Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ₂ : ℝ)) ≤
          Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hε2 : (0 : ℝ) ≤ ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ ε / 2)
        have hrle : (multRank Γ₂ : ℝ) ≤ (multRank Γ : ℝ) := Nat.cast_le.mpr hΓ₂_rank
        exact mul_le_mul_of_nonneg_left hrle hε2
      have hCpos : 0 ≤ C_eq (n - s + 1) := by linarith [hC_ge (n - s + 1) (by omega) (by omega)]
      exact le_trans hcard_leR (le_trans hcard₂ (mul_le_mul_of_nonneg_left hexp_le hCpos))
    -- Combine ratioImg count and fiber count for bucket I
    have hcard_eq : (bucket I).card = ∑ ρ ∈ ratioImg, ((bucket I).filter (fun y => φ₁ y = ρ)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_filter, ratioImg, Finset.mem_image]
        constructor
        · intro hy; exact ⟨φ₁ y, ⟨y, hy, rfl⟩, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      · intro ρ₁ _ ρ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    have hsumR : ((bucket I).card : ℝ) ≤
        (ratioImg.card : ℝ) * (C_eq (n - s + 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := by
      rw [hcard_eq, Nat.cast_sum]
      calc ∑ ρ ∈ ratioImg, (((bucket I).filter (fun y => φ₁ y = ρ)).card : ℝ)
          ≤ ∑ _ρ ∈ ratioImg, (C_eq (n - s + 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) :=
            Finset.sum_le_sum hfiber_card
        _ = (ratioImg.card : ℝ) * (C_eq (n - s + 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := by
            simp
    have hC2pos : 0 ≤ C_eq (n - s + 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
      mul_nonneg (by linarith [hC_ge (n - s + 1) (by omega) (by omega)]) (le_of_lt (Real.exp_pos _))
    have hprod := le_trans hsumR (mul_le_mul_of_nonneg_right hratio_card hC2pos)
    have hexp_mul :
        Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) *
        Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) =
        Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc ((bucket I).card : ℝ)
        ≤ C_eq (s - 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) *
          (C_eq (n - s + 1) * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := hprod
      _ = C_eq (s - 1) * C_eq (n - s + 1) *
          (Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) *
           Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := by ring
      _ = C_eq (s - 1) * C_eq (n - s + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
          rw [hexp_mul]
  -- Step 5: Sum over all I ∈ candI, grouping by s = I.card ∈ Icc 2 n
  have hS_le : (S.card : ℝ) ≤ ∑ I ∈ candI, ((bucket I).card : ℝ) := by
    have hnat : S.card ≤ ∑ I ∈ candI, (bucket I).card :=
      le_trans (Finset.card_le_card hScov) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hcand_le : ∑ I ∈ candI, ((bucket I).card : ℝ) ≤
      ∑ I ∈ candI, C_eq (I.card - 1) * C_eq (n - I.card + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) :=
    Finset.sum_le_sum hbucket_bound
  have hgroup :
      ∑ I ∈ candI, C_eq (I.card - 1) * C_eq (n - I.card + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) ≤
      (∑ s ∈ Finset.Icc 2 n, (Nat.choose n s : ℝ) * C_eq (s - 1) * C_eq (n - s + 1)) *
        Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
    have hsub : candI ⊆ (Finset.Icc 2 n).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      intro I hI
      simp only [candI, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      refine Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨hI.2, ?_⟩, ?_⟩
      · calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
          _ = n := Fintype.card_fin n
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, rfl⟩
    have hnonneg : ∀ I ∈ (Finset.Icc 2 n).biUnion (fun s => (Finset.univ : Finset (Fin n)).powersetCard s),
        0 ≤ C_eq (I.card - 1) * C_eq (n - I.card + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      intro I hI
      rw [Finset.mem_biUnion] at hI
      obtain ⟨s, hs, hIs⟩ := hI
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_powersetCard] at hIs
      have h1 : 0 ≤ C_eq (I.card - 1) := by linarith [hC_ge (I.card - 1) (by omega) (by omega)]
      have h2 : 0 ≤ C_eq (n - I.card + 1) := by linarith [hC_ge (n - I.card + 1) (by omega) (by omega)]
      exact mul_nonneg (mul_nonneg h1 h2) (le_of_lt (Real.exp_pos _))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I hI _ => hnonneg I hI)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 n : Set ℕ)
        (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I hI₁ hI₂
      exact hne ((Finset.mem_powersetCard.mp hI₁).2.symm.trans (Finset.mem_powersetCard.mp hI₂).2)
    rw [Finset.sum_biUnion hdisj] at h1
    have hinner : ∀ s ∈ Finset.Icc 2 n,
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          C_eq (I.card - 1) * C_eq (n - I.card + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) =
        (Nat.choose n s : ℝ) * C_eq (s - 1) * C_eq (n - s + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      intro s _
      have hcongr : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            C_eq (I.card - 1) * C_eq (n - I.card + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) =
          ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            C_eq (s - 1) * C_eq (n - s + 1) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [(Finset.mem_powersetCard.mp hI).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hinner] at h1
    rw [Finset.sum_mul]
    exact h1
  exact le_trans hS_le (le_trans hcand_le hgroup)

/-! ### C11 & C12 — Proposition 5.1 & Theorem 1.1 (Well-Founded Lexicographic Induction) -/

/-- **Proposition 5.1:** Uniform subexponential family bound
by genuine well-founded lexicographic induction on `(fiberDim Y, baseDim Y)`. -/
theorem proposition_5_1_family_bound_proved
    {n : ℕ} (hn : 2 ≤ n)
    (vojta : OAI26TruncatedVojtaInput)
    (ant : GlobalPrepANTInput n)
    (eng : FamilyStratificationEngine n vojta ant)
    (hM_lower : ∀ m, 1 ≤ m → m ≤ n - 1 → UnitEquationBound m)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℚ) (hε : 0 < ε)
    (C₀ C₁ : ℚ) (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (Y : eng.Family) :
    ∃ C_fam : ℝ, 1 ≤ C_fam ∧
      ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ {F : Subfield K} (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin n → Kˣ) (b : eng.BasePt Y K F) (S : Finset (Fin n → Kˣ)),
            (∀ y ∈ S, eng.inFiber Y b y) →
            PreparedFamilySet ant Γ a F C₀ C₁ (eng.baseHeight Y b) S →
            (S.card : ℝ) ≤ C_fam * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
  -- Extract lower-arity constants C_eq m for 1 ≤ m ≤ n - 1 at tolerance ε / 2
  have hε2 : 0 < ε / 2 := by linarith
  have hC_lower : ∀ m, 1 ≤ m → m ≤ n - 1 →
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
          ∀ (Γ : Subgroup (Fin m → Kˣ)), FiniteMultRank Γ →
            ∀ (a : Fin m → Kˣ),
              (unitSolSet Γ a).Finite ∧
              ((unitSolSet Γ a).ncard : ℝ) ≤
                C * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
    fun m hm1 hmn => hM_lower m hm1 hmn d hd (ε / 2) hε2
  classical
  let C_eq : ℕ → ℝ := fun m =>
    if h : 1 ≤ m ∧ m ≤ n - 1 then (hC_lower m h.1 h.2).choose else 1
  have hC_ge : ∀ m, 1 ≤ m → m ≤ n - 1 → 1 ≤ C_eq m := by
    intro m hm1 hmn
    simp only [C_eq, dif_pos (And.intro hm1 hmn)]
    exact (hC_lower m hm1 hmn).choose_spec.1
  have hM_spec : ∀ m, 1 ≤ m → m ≤ n - 1 →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin m → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin m → Kˣ),
            (unitSolSet Γ a).Finite ∧
            ((unitSolSet Γ a).ncard : ℝ) ≤
              C_eq m * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) := by
    intro m hm1 hmn
    simp only [C_eq, dif_pos (And.intro hm1 hmn)]
    exact (hC_lower m hm1 hmn).choose_spec.2
  let C_drop : ℝ :=
    ∑ s ∈ Finset.Icc 2 n, (Nat.choose n s : ℝ) * C_eq (s - 1) * C_eq (n - s + 1)
  have hC_drop_nonneg : 0 ≤ C_drop := by
    apply Finset.sum_nonneg
    intro s hs
    rw [Finset.mem_Icc] at hs
    have h1 : 0 ≤ C_eq (s - 1) := by linarith [hC_ge (s - 1) (by omega) (by omega)]
    have h2 : 0 ≤ C_eq (n - s + 1) := by linarith [hC_ge (n - s + 1) (by omega) (by omega)]
    positivity
  -- Well-founded lexicographic induction on (p, q) = (fiberDim Y, baseDim Y)
  -- Quantify C₁ inside the induction because C₁ grows to C_lift * C₁ + N - 1!
  suffices hind : ∀ (pq : ℕ × ℕ) (Y : eng.Family),
      (eng.fiberDim Y, eng.baseDim Y) = pq →
      ∀ (C₁ : ℚ), 1 ≤ C₁ →
        ∃ C_fam : ℝ, 1 ≤ C_fam ∧
          ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
            ∀ {F : Subfield K} (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
              ∀ (a : Fin n → Kˣ) (b : eng.BasePt Y K F) (S : Finset (Fin n → Kˣ)),
                (∀ y ∈ S, eng.inFiber Y b y) →
                PreparedFamilySet ant Γ a F C₀ C₁ (eng.baseHeight Y b) S →
                (S.card : ℝ) ≤ C_fam * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) from
    hind (eng.fiberDim Y, eng.baseDim Y) Y rfl C₁ hC₁
  intro pq
  refine (WellFounded.prod_lex (ra := (· < ·)) (rb := (· < ·))
    Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction
    (C := fun pq => ∀ (Y : eng.Family), (eng.fiberDim Y, eng.baseDim Y) = pq →
      ∀ (C₁ : ℚ), 1 ≤ C₁ →
        ∃ C_fam : ℝ, 1 ≤ C_fam ∧
          ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
            ∀ {F : Subfield K} (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
              ∀ (a : Fin n → Kˣ) (b : eng.BasePt Y K F) (S : Finset (Fin n → Kˣ)),
                (∀ y ∈ S, eng.inFiber Y b y) →
                PreparedFamilySet ant Γ a F C₀ C₁ (eng.baseHeight Y b) S →
                (S.card : ℝ) ≤ C_fam * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) pq ?_
  intro ⟨p, q⟩ ih Y hpq C₁ hC₁
  have hp : eng.fiberDim Y = p := congrArg Prod.fst hpq
  have hq : eng.baseDim Y = q := congrArg Prod.snd hpq
  by_cases hp0 : p = 0
  · -- Base case p = 0: Lemma 5.2 zero-dimensional Bézout bound
    obtain ⟨D_fin, hDfin⟩ := eng.zero_dim_bound Y (hp.trans hp0)
    refine ⟨max 1 (D_fin : ℝ), le_max_left _ _, ?_⟩
    intro K _ _ _ F Γ _ a b S hSfib _
    have h1 : (S.card : ℝ) ≤ (D_fin : ℝ) := by exact_mod_cast hDfin b S hSfib
    have h2 : (D_fin : ℝ) ≤ max 1 (D_fin : ℝ) := le_max_right _ _
    have hexp : 1 ≤ Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      rw [Real.one_le_exp_iff]; positivity
    nlinarith [le_max_left (1 : ℝ) (D_fin : ℝ)]
  · -- Inductive step p > 0: apply eng.step_decompose -> vojta -> badFams/B_Northcott/sliceFams -> amplification + anchor cuts + var-drop!
    have hp_pos : 0 < eng.fiberDim Y := by omega
    obtain ⟨μ, C_lift, C₂, hClift, hC₂, V, hV_step⟩ :=
      eng.step_decompose Y hp_pos d hd C₀ C₁ hC₀ hC₁
    let M : ℕ := 2 * n ^ 2
    let C₁' : ℚ := C_lift * C₁
    have hC₁' : 1 ≤ C₁' := by
      have : (1 : ℚ) * 1 ≤ C_lift * C₁ := mul_le_mul hClift hC₁ (by positivity) (by positivity)
      simpa [C₁'] using this
    let N : ℕ := Int.toNat ⌊(2 * (M : ℚ) * (C₀ + (C₂ : ℚ) * C₁') + C₁' : ℚ)⌋ + 2
    have hN1 : 1 ≤ N := by simp [N]
    let C₃ : ℚ := C₁' + (N : ℚ) - 1
    have hC₃ : 1 ≤ C₃ := by
      have hN2 : (2 : ℚ) ≤ (N : ℚ) := by
        have : 2 ≤ N := by simp [N]
        exact_mod_cast this
      simp only [C₃]; linarith
    -- Call UNREFEREED [OAI26] Theorem A (`vojta.vojta_ineq`) at η = 1 / (2M) FIRST!
    have hM_pos : 0 < (2 * (M : ℚ)) := by simp only [M]; positivity
    obtain ⟨Z₀, C_voj, hCvoj, hZ₀_prop, hZ₀_bdry, hVoj_ineq⟩ :=
      vojta.vojta_ineq V d hd (1 / (2 * (M : ℚ))) (by positivity)
    have hVoj_real : ∀ w : vojta.Point V, w ∉ Z₀ → vojta.resDeg V w ≤ d →
        vojta.hL V w ≤ vojta.rootDisc V w + vojta.contactCount V w +
          (1 / (2 * (M : ℝ))) * vojta.hA V w + (C_voj : ℝ) := by
      intro w hw hdw
      have h := hVoj_ineq w hw hdw
      simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] using h
    -- Obtain badFams, B_Northcott, sliceFams AFTER (Z₀, C_voj), still before K, Γ, S!
    obtain ⟨badFams, B_Northcott, sliceFams, hbad_lt, hslice_lt, hdecomp⟩ :=
      hV_step Z₀ C_voj hCvoj hZ₀_prop hZ₀_bdry hVoj_real
    -- Apply IH to every badFam in badFams (at C₁) and every sliceFam in sliceFams (at C₃)
    have hbad_IH : ∀ i : Fin badFams.length,
        ∃ C_b : ℝ, 1 ≤ C_b ∧
          ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
            ∀ {F : Subfield K} (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
              ∀ (a : Fin n → Kˣ) (b : eng.BasePt (badFams.get i) K F) (S : Finset (Fin n → Kˣ)),
                (∀ y ∈ S, eng.inFiber (badFams.get i) b y) →
                PreparedFamilySet ant Γ a F C₀ C₁ (eng.baseHeight (badFams.get i) b) S →
                (S.card : ℝ) ≤ C_b * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      intro i
      have hmem : badFams.get i ∈ badFams := List.get_mem badFams i
      have hlt : Prod.Lex (· < ·) (· < ·)
          (eng.fiberDim (badFams.get i), eng.baseDim (badFams.get i)) (p, q) := by
        rcases hbad_lt (badFams.get i) hmem with h1 | ⟨h1, h2⟩
        · exact Prod.Lex.left _ _ (hp ▸ h1)
        · rw [← hp, ← hq]; rw [h1]; exact Prod.Lex.right _ h2
      exact ih _ hlt (badFams.get i) rfl C₁ hC₁
    have hslice_IH : ∀ t : Fin N,
        ∃ C_s : ℝ, 1 ≤ C_s ∧
          ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
            ∀ {F : Subfield K} (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
              ∀ (a : Fin n → Kˣ) (b : eng.BasePt (sliceFams t) K F) (S : Finset (Fin n → Kˣ)),
                (∀ y ∈ S, eng.inFiber (sliceFams t) b y) →
                PreparedFamilySet ant Γ a F C₀ C₃ (eng.baseHeight (sliceFams t) b) S →
                (S.card : ℝ) ≤ C_s * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      intro t
      have hlt : Prod.Lex (· < ·) (· < ·)
          (eng.fiberDim (sliceFams t), eng.baseDim (sliceFams t)) (p, q) :=
        Prod.Lex.left _ _ (hp ▸ hslice_lt t)
      exact ih _ hlt (sliceFams t) rfl C₃ hC₃
    let C_bad_sum : ℝ := ∑ i : Fin badFams.length, (hbad_IH i).choose
    let C_slice_sum : ℝ := ∑ t : Fin N, (hslice_IH t).choose
    let C_tot : ℝ := max 1 (C_bad_sum + (μ : ℝ) * C_drop +
      (μ : ℝ) * ((B_Northcott : ℝ) + (N : ℝ) + C_slice_sum))
    refine ⟨C_tot, le_max_left _ _, ?_⟩
    intro K _ _ hKd F Γ hΓ a b S hSfib hSprep
    obtain ⟨S_bad, S_lin, S_amp, hcov, hbad_spec, hlin_spec, hamp_spec⟩ :=
      hdecomp hKd Γ a b S hSfib hSprep
    -- Coverage inequality on card S
    have hcard_cov : (S.card : ℝ) ≤
        (∑ i : Fin badFams.length, ((S_bad i).card : ℝ)) +
        (∑ j : Fin μ, ((S_lin j).card : ℝ)) +
        (∑ j : Fin μ, ((S_amp j).card : ℝ)) := by
      have hsub : S ⊆ (Finset.univ.biUnion S_bad) ∪ ((Finset.univ.biUnion S_lin) ∪ (Finset.univ.biUnion S_amp)) := by
        intro y hy
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        rcases hcov y hy with h | h | h
        · left; exact h
        · right; left; exact h
        · right; right; exact h
      have hnat : S.card ≤ (∑ i, (S_bad i).card) + ((∑ j, (S_lin j).card) + (∑ j, (S_amp j).card)) :=
        calc S.card
            ≤ ((Finset.univ.biUnion S_bad) ∪ ((Finset.univ.biUnion S_lin) ∪ (Finset.univ.biUnion S_amp))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.biUnion S_bad).card + ((Finset.univ.biUnion S_lin) ∪ (Finset.univ.biUnion S_amp)).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.univ.biUnion S_bad).card + ((Finset.univ.biUnion S_lin).card + (Finset.univ.biUnion S_amp).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ (∑ i, (S_bad i).card) + ((∑ j, (S_lin j).card) + (∑ j, (S_amp j).card)) :=
              Nat.add_le_add Finset.card_biUnion_le (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
      have hcast : (S.card : ℝ) ≤ (∑ i, ((S_bad i).card : ℝ)) + ((∑ j, ((S_lin j).card : ℝ)) + (∑ j, ((S_amp j).card : ℝ))) := by
        exact_mod_cast hnat
      linarith
    -- Bound 1: S_bad via badFams IH (guarded on nonempty bucket!)
    have hbad_bound : ∑ i : Fin badFams.length, ((S_bad i).card : ℝ) ≤
        C_bad_sum * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨_, hb_ne⟩ := hbad_spec i
      by_cases hi : (S_bad i).Nonempty
      · obtain ⟨b', hb'fib, hb'prep⟩ := hb_ne hi
        exact (hbad_IH i).choose_spec.2 hKd Γ hΓ a b' (S_bad i) hb'fib hb'prep
      · rw [Finset.not_nonempty_iff_eq_empty] at hi
        rw [hi, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by linarith [(hbad_IH i).choose_spec.1]) (le_of_lt (Real.exp_pos _))
    -- Bound 2: S_lin via our PROVED Lemma 5.4 (`lemma_5_4_variable_reduction_proved`)
    have hlin_bound : ∑ j : Fin μ, ((S_lin j).card : ℝ) ≤
        ((μ : ℝ) * C_drop) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      have hj_le : ∀ j : Fin μ, ((S_lin j).card : ℝ) ≤ C_drop * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
        intro j
        obtain ⟨hsub_j, μ_vec, hμ_nt, hμ_rel⟩ := hlin_spec j
        exact lemma_5_4_variable_reduction_proved hn hd hε C_eq hC_ge hM_spec hKd (L := K)
          Γ hΓ a (S_lin j) (fun y hy => hSprep.subset_sol y (hsub_j hy)) μ_vec hμ_nt
          (fun y hy => by simpa using hμ_rel y hy)
      calc ∑ j : Fin μ, ((S_lin j).card : ℝ)
          ≤ ∑ _j : Fin μ, (C_drop * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) :=
            Finset.sum_le_sum (fun j _ => hj_le j)
        _ = ((μ : ℝ) * C_drop) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by simp [mul_assoc]
    -- Bound 3: S_amp via PROVED Prop 4.3 amplification + PROVED Prop 4.4 greedy anchor cuts + sliceFams IH!
    let H_thr : ℝ := 2 * (M : ℝ) * (C_voj : ℝ) + (N : ℝ) - 1
    have hamp_bound : ∑ j : Fin μ, ((S_amp j).card : ℝ) ≤
        ((μ : ℝ) * ((B_Northcott : ℝ) + (N : ℝ) + C_slice_sum)) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      have hj_le : ∀ j : Fin μ, ((S_amp j).card : ℝ) ≤
          ((B_Northcott : ℝ) + (N : ℝ) + C_slice_sum) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
        intro j
        obtain ⟨hsub_j, b_h, hamp_ne⟩ := hamp_spec j
        by_cases hemp : (S_amp j).Nonempty
        · obtain ⟨hbase_j, hNorth_j, Z_b, hZb_prop, hlift_j, hslice_j⟩ := hamp_ne hemp
          let S_lo := (S_amp j).filter (fun y => ant.H y ≤ H_thr)
          let S_hi := (S_amp j).filter (fun y => H_thr < ant.H y)
          have hsplit : (S_amp j).card = S_lo.card + S_hi.card := by
            have hdisj : Disjoint S_lo S_hi := by
              rw [Finset.disjoint_left]
              intro y hy₁ hy₂
              have h1 := (Finset.mem_filter.mp hy₁).2
              have h2 := (Finset.mem_filter.mp hy₂).2
              linarith
            have hunion : S_lo ∪ S_hi = S_amp j := by
              ext y
              simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
              · intro hy
                rcases le_or_gt (ant.H y) H_thr with h | h
                · exact Or.inl ⟨hy, h⟩
                · exact Or.inr ⟨hy, h⟩
            rw [← hunion, Finset.card_union_of_disjoint hdisj]
          -- Lift S_hi into Option (Fin n → Kˣ) via Option.some and PROVE grid containment!
          let S_hi_opt : Finset (Option (Fin n → Kˣ)) := S_hi.image Option.some
          have hS_hi_opt_card : S_hi_opt.card = S_hi.card :=
            Finset.card_image_of_injective _ (Option.some_injective _)
          let H_opt : Option (Fin n → Kˣ) → ℝ := fun o => Option.elim o 1 ant.H
          have hgrid : ∀ f : Fin N → Option (Fin n → Kˣ), (∀ i, f i ∈ S_hi_opt) → f ∈ Z_b := by
            intro f hf
            have hf_some : ∀ i, ∃ x ∈ S_hi, f i = some x := by
              intro i
              have hi := hf i
              rw [Finset.mem_image] at hi
              obtain ⟨x, hx, hfx⟩ := hi
              exact ⟨x, hx, hfx.symm⟩
            let f0 : Fin N → (Fin n → Kˣ) := fun i => (hf_some i).choose
            have hf0_mem : ∀ i, f0 i ∈ S_hi := fun i => (hf_some i).choose_spec.1
            have hf_eq : f = fun i => some (f0 i) := funext (fun i => (hf_some i).choose_spec.2)
            rw [hf_eq]
            by_contra hfZ
            obtain ⟨w, hwZ, hwd, hSeg, hCont⟩ := hlift_j f0 hf0_mem hfZ
            have hVoj := hVoj_real w hwZ hwd
            have hShi_ne : S_hi.Nonempty := ⟨f0 ⟨0, by omega⟩, hf0_mem ⟨0, by omega⟩⟩
            obtain ⟨u_min, hu_mem, hu_min⟩ := Finset.exists_min_image S_hi ant.H hShi_ne
            set H_min := ant.H u_min
            have hHmin_gt : H_thr < H_min := (Finset.mem_filter.mp hu_mem).2
            have hu_in_S : u_min ∈ S := hsub_j (Finset.mem_filter.mp hu_mem).1
            have hu_in_amp : u_min ∈ S_amp j := (Finset.mem_filter.mp hu_mem).1
            have hsum_ge : (N : ℝ) * (H_min - 1) ≤ ∑ i : Fin N, (ant.H (f0 i) - 1) := by
              calc (N : ℝ) * (H_min - 1)
                  = ∑ _i : Fin N, (H_min - 1) := by simp; ring
                _ ≤ ∑ i : Fin N, (ant.H (f0 i) - 1) := by
                    apply Finset.sum_le_sum
                    intro i _
                    linarith [hu_min (f0 i) (hf0_mem i)]
            have hbh_le : 1 + b_h ≤ (C₁' : ℝ) * H_min := hbase_j u_min hu_in_amp
            have hcomp_le : ant.rootDisc F + ant.suppWeight F S_hi ≤ (C₀ : ℝ) * H_min := by
              have hmono := ant.suppWeight_mono F
                (Subset.trans (Finset.filter_subset (fun y => H_thr < ant.H y) (S_amp j)) hsub_j)
              have hcompS := hSprep.comp_bound ⟨u_min, hu_in_S⟩ u_min hu_in_S
              linarith
            have hM2_pos : (0 : ℝ) < 2 * (M : ℝ) := by simp only [M]; positivity
            have hineq : (1 / (2 * (M : ℝ))) * ((N : ℝ) * (H_min - 1) - ((C₁' : ℝ) * H_min - 1)) ≤
                ((C₀ : ℝ) + (C₂ : ℝ) * (C₁' : ℝ)) * H_min + (C_voj : ℝ) := by
              have h1 : (1 / (2 * (M : ℝ))) * ((N : ℝ) * (H_min - 1) - ((C₁' : ℝ) * H_min - 1)) ≤
                  (1 / (2 * (M : ℝ))) * ((∑ i : Fin N, (ant.H (f0 i) - 1)) - b_h) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith
              have h2 : vojta.hL V w - (1 / (2 * (M : ℝ))) * vojta.hA V w ≤
                  vojta.rootDisc V w + vojta.contactCount V w + (C_voj : ℝ) := by linarith
              have h3 : (C₂ : ℝ) * (1 + b_h) ≤ (C₂ : ℝ) * ((C₁' : ℝ) * H_min) :=
                mul_le_mul_of_nonneg_left hbh_le (by positivity)
              linarith
            exact proposition_4_3_amplification_core_proved (by omega : 1 ≤ n) C₀ C₁'
              (by linarith) (by linarith) C₂ C_voj hC₂ hCvoj H_min hHmin_gt hineq
          -- Now invoke our PROVED Proposition 4.4(2) greedy anchor cuts on S_hi_opt!
          obtain ⟨t_max, ht_max, anch_opt, R_opt, hanch_sub, hR_sub, hShi_card, hR_inv⟩ :=
            proposition_4_4_greedy_anchor_cuts_proved hN1 S_hi_opt H_opt
              (fun u hu => by
                rw [Finset.mem_image] at hu; obtain ⟨x, _, rfl⟩ := hu
                exact ant.H_ge_one x)
              b_h (C₁' : ℝ)
              (fun u hu => by
                rw [Finset.mem_image] at hu; obtain ⟨x, hx, rfl⟩ := hu
                exact hbase_j x (Finset.mem_filter.mp hx).1)
              Z_b hZb_prop hgrid
          -- Unwrap Option.some anchors and buckets back to Fin n → Kˣ
          have hanch_unwrap : ∀ i : Fin t_max, ∃ x ∈ S_hi, anch_opt i = some x := by
            intro i
            have hi := hanch_sub i
            rw [Finset.mem_image] at hi
            obtain ⟨x, hx, hfx⟩ := hi
            exact ⟨x, hx, hfx.symm⟩
          let anch : Fin t_max → (Fin n → Kˣ) := fun i => (hanch_unwrap i).choose
          have hanch_amp : ∀ i : Fin t_max, anch i ∈ S_amp j :=
            fun i => (Finset.mem_filter.mp (hanch_unwrap i).choose_spec.1).1
          have hanch_eq : ∀ i : Fin t_max, anch_opt i = some (anch i) :=
            fun i => (hanch_unwrap i).choose_spec.2
          let R : Fin (t_max + 1) → Finset (Fin n → Kˣ) := fun t =>
            S_hi.filter (fun x => some x ∈ R_opt t)
          have hR_card_eq : ∀ t : Fin (t_max + 1), (R t).card = (R_opt t).card := by
            intro t
            have himg : (R t).image Option.some = R_opt t := by
              ext o
              simp only [R, Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨x, ⟨_, hxo⟩, rfl⟩; exact hxo
              · intro ho
                have ho_hi : o ∈ S_hi_opt := hR_sub t ho
                rw [Finset.mem_image] at ho_hi
                obtain ⟨x, hx, rfl⟩ := ho_hi
                exact ⟨x, ⟨hx, ho⟩, rfl⟩
            rw [← himg, Finset.card_image_of_injective _ (Option.some_injective _)]
          -- Bound each bucket R t using sliceFams ⟨t.1, _⟩ IH at C₃ = C₁' + N - 1 (guarded on nonempty R t)!
          have hR_bound : ∀ t : Fin (t_max + 1),
              ((R_opt t).card : ℝ) ≤
                (hslice_IH ⟨t.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht_max⟩).choose *
                Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
            intro t
            rw [← hR_card_eq t]
            let tFin : Fin N := ⟨t.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht_max⟩
            by_cases hRt_ne : (R t).Nonempty
            · let a_pref : Fin t.1 → (Fin n → Kˣ) :=
                fun ℓ => anch ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩
              have hpref_opt : (fun ℓ : Fin t.1 => anch_opt ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩) =
                  (fun ℓ : Fin t.1 => some (a_pref ℓ)) := funext (fun ℓ => hanch_eq _)
              obtain ⟨hpr, hsl, hbh_t⟩ := hR_inv t
              rw [hpref_opt] at hpr hsl hbh_t
              have hR_amp : R t ⊆ S_amp j :=
                Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              obtain ⟨b_t, hbt_h, hbt_fib⟩ := hslice_j tFin a_pref (R t)
                (fun ℓ => hanch_amp _) hpr
                (fun y hy => hsl (some y) (Finset.mem_filter.mp hy).2) hR_amp hRt_ne
              have hRt_prep : PreparedFamilySet ant Γ a F C₀ C₃ (eng.baseHeight (sliceFams tFin) b_t) (R t) := by
                refine ⟨fun y hy => hSprep.subset_sol y (hsub_j (hR_amp hy)),
                  fun y hy => hSprep.same_field y (hsub_j (hR_amp hy)), ?_, ?_⟩
                · intro _ y hy
                  have hmono := ant.suppWeight_mono F (Subset.trans hR_amp hsub_j)
                  have hcompS := hSprep.comp_bound ⟨y, hsub_j (hR_amp hy)⟩ y (hsub_j (hR_amp hy))
                  linarith
                · intro _ y hy
                  rw [hbt_h]
                  have := hbh_t (some y) (Finset.mem_filter.mp hy).2
                  simpa [H_opt, C₃] using this
              exact (hslice_IH tFin).choose_spec.2 hKd Γ hΓ a b_t (R t) hbt_fib hRt_prep
            · rw [Finset.not_nonempty_iff_eq_empty] at hRt_ne
              rw [hRt_ne, Finset.card_empty, Nat.cast_zero]
              exact mul_nonneg (by linarith [(hslice_IH tFin).choose_spec.1]) (le_of_lt (Real.exp_pos _))
          -- Sum over t : Fin (t_max + 1) ≤ C_slice_sum * exp(ε r)
          have hsumR_le : ∑ t : Fin (t_max + 1), ((R_opt t).card : ℝ) ≤
              C_slice_sum * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
            calc ∑ t : Fin (t_max + 1), ((R_opt t).card : ℝ)
                ≤ ∑ t : Fin (t_max + 1),
                    (hslice_IH ⟨t.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht_max⟩).choose *
                    Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := Finset.sum_le_sum (fun t _ => hR_bound t)
              _ = (∑ t : Fin (t_max + 1),
                    (hslice_IH ⟨t.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht_max⟩).choose) *
                    Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by rw [← Finset.sum_mul]
              _ ≤ C_slice_sum * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
                  apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
                  let emb : Fin (t_max + 1) ↪ Fin N :=
                    ⟨fun t => ⟨t.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht_max⟩,
                     fun t₁ t₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
                  have hmap : ∑ t : Fin (t_max + 1), (hslice_IH (emb t)).choose =
                      ∑ t ∈ Finset.univ.map emb, (hslice_IH t).choose := by
                    rw [Finset.sum_map]
                  rw [hmap]
                  exact Finset.sum_le_univ_sum_of_nonneg (fun t => by linarith [(hslice_IH t).choose_spec.1])
          have hSloR : (S_lo.card : ℝ) ≤ (B_Northcott : ℝ) := Nat.cast_le.mpr hNorth_j
          have hShiR : (S_hi.card : ℝ) ≤ (t_max : ℝ) + ∑ t : Fin (t_max + 1), ((R_opt t).card : ℝ) := by
            rw [← hS_hi_opt_card]; exact_mod_cast hShi_card
          have htmaxR : (t_max : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt ht_max)
          have hexp1 : 1 ≤ Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
            rw [Real.one_le_exp_iff]; positivity
          have hBN0 : (0 : ℝ) ≤ (B_Northcott : ℝ) + (N : ℝ) := by positivity
          have hsplitR : ((S_amp j).card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
            exact_mod_cast hsplit
          nlinarith
        · -- S_amp j is empty -> card = 0
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          have hCs0 : 0 ≤ C_slice_sum :=
            Finset.sum_nonneg (fun t _ => by linarith [(hslice_IH t).choose_spec.1])
          exact mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))
      calc ∑ j : Fin μ, ((S_amp j).card : ℝ)
          ≤ ∑ _j : Fin μ, (((B_Northcott : ℝ) + (N : ℝ) + C_slice_sum) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) :=
            Finset.sum_le_sum (fun j _ => hj_le j)
        _ = ((μ : ℝ) * ((B_Northcott : ℝ) + (N : ℝ) + C_slice_sum)) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
            simp [mul_assoc]
    -- Final assembly for Y
    have hCtot_ge : C_bad_sum + (μ : ℝ) * C_drop + (μ : ℝ) * ((B_Northcott : ℝ) + (N : ℝ) + C_slice_sum) ≤ C_tot :=
      le_max_right _ _
    have hexp_pos : 0 < Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := Real.exp_pos _
    nlinarith

/-- **Theorem 1.1:** Hypothesis-parametrized on
`proposition_2_6_global_prep` and `remark_2_7_delta_budget` (wired in `Paper/Statements.lean`
from `Proofs/Compression.lean`). -/
theorem theorem_1_1_unit_equations_of_prep
    (vojta : OAI26TruncatedVojtaInput)
    (ant : ∀ m, 2 ≤ m → GlobalPrepANTInput m)
    (eng : ∀ m (hm : 2 ≤ m), FamilyStratificationEngine m vojta (ant m hm))
    (hRem27 : ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
      -2 * δ ≤ Real.log (1 - δ) ∧
      ∀ (ε : ℝ) (r : ℕ), 0 < ε → δ ≤ ε / 4 →
        ((1 - δ) ^ (r + 1))⁻¹ ≤ Real.exp ((ε / 2) * ((r : ℝ) + 1)))
    (hProp26 : ∀ {n : ℕ} (hn : 2 ≤ n) (ant_n : GlobalPrepANTInput n)
      {d : ℕ} (_ : 1 ≤ d) {δ : ℚ} (_ : 0 < δ) (_ : δ < 1 / 2)
      {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
      ∀ (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
        ∀ (a : Fin n → Kˣ) (T₀ : Finset (Fin n → Kˣ)),
          T₀.Nonempty → (∀ y ∈ T₀, y ∈ cosetSolSet Γ a) →
          ∃ (F : Subfield K) (P' : Finset (Fin n → Kˣ)),
            P' ⊆ T₀ ∧ P'.Nonempty ∧
            (∀ y ∈ P', ant_n.coordField y = F) ∧
            ((δ : ℝ) / (2 * (d : ℝ) ^ d)) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) * (T₀.card : ℝ) ≤
              (P'.card : ℝ) ∧
            ∀ Ssub : Finset (Fin n → Kˣ), Ssub ⊆ P' → Ssub.Nonempty →
              ∀ y ∈ Ssub, ant_n.rootDisc F + ant_n.suppWeight F Ssub ≤
                ((3 * (d : ℚ) + 4 * (n : ℚ) / δ : ℚ) : ℝ) * ant_n.H y) :
    ∀ n : ℕ, 1 ≤ n → UnitEquationBound n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  by_cases hn1 : n = 1
  · subst hn1; exact unitEquationBound_one
  · have hn2 : 2 ≤ n := by omega
    have hM_lower : ∀ m, 1 ≤ m → m ≤ n - 1 → UnitEquationBound m :=
      fun m hm1 hmn => ih m (by omega) hm1
    intro d hd ε hε
    let δ : ℚ := min (1 / 4) (ε / 4)
    have hδ₀ : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ₁ : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_le_ε4 : (δ : ℝ) ≤ (ε : ℝ) / 4 := by
      have : δ ≤ ε / 4 := min_le_right _ _
      exact_mod_cast this
    let C₀ : ℚ := 3 * (d : ℚ) + 4 * (n : ℚ) / δ
    have hC₀ : 1 ≤ C₀ := by
      have h1 : (1 : ℚ) ≤ 3 * (d : ℚ) := by
        have : (1 : ℚ) ≤ (d : ℚ) := Nat.one_le_cast.mpr hd
        linarith
      have h2 : (0 : ℚ) ≤ 4 * (n : ℚ) / δ := by positivity
      linarith
    obtain ⟨C_fam, hCfam1, hCfam⟩ :=
      proposition_5_1_family_bound_proved hn2 vojta (ant n hn2) (eng n hn2)
        hM_lower d hd (ε / 2) (by linarith) C₀ 1 hC₀ le_rfl (eng n hn2).rootFamily
    let C_eq : ℝ := max 1 (((2 * (d : ℝ) ^ d) / (δ : ℝ)) * Real.exp ((ε : ℝ) / 2) * C_fam)
    refine ⟨C_eq, le_max_left _ _, ?_⟩
    intro K _ _ hKd Γ hΓ a
    -- First show EVERY finite subset T₀ ⊆ cosetSolSet Γ a has card ≤ C_eq * exp(ε r)
    have hfin_bound : ∀ (T₀ : Finset (Fin n → Kˣ)), (∀ y ∈ T₀, y ∈ cosetSolSet Γ a) →
        (T₀.card : ℝ) ≤ C_eq * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      intro T₀ hT₀
      by_cases hne : T₀.Nonempty
      · obtain ⟨F, P', hP'sub, hP'ne, hP'field, hP'card, hP'comp⟩ :=
          hProp26 hn2 (ant n hn2) hd hδ₀ hδ₁ hKd Γ hΓ a T₀ hne hT₀
        have hP'prep : PreparedFamilySet (ant n hn2) Γ a F C₀ 1
            ((eng n hn2).baseHeight (eng n hn2).rootFamily ((eng n hn2).root_base_pt K F)) P' := by
          refine ⟨fun y hy => hT₀ y (hP'sub hy), hP'field, ?_, ?_⟩
          · intro hne' y hy
            exact hP'comp P' Subset.rfl hne' y hy
          · intro _ y _
            rw [(eng n hn2).root_base_height K F]
            simpa using (ant n hn2).H_ge_one y
        have hP'upper := hCfam hKd Γ hΓ a ((eng n hn2).root_base_pt K F) P'
          (fun y hy => (eng n hn2).root_in_fiber K F y
            (hT₀ y (hP'sub hy)).2.1 (hT₀ y (hP'sub hy)).2.2 (hP'field y hy)) hP'prep
        -- Combine hP'card, hP'upper, and Remark 2.7!
        have hδ_lt_halfR : (δ : ℝ) < 1 / 2 := by
          simpa using (Rat.cast_lt (K := ℝ)).mpr hδ₁
        have hRem := (hRem27 (δ : ℝ) (by exact_mod_cast hδ₀) hδ_lt_halfR).2
          (ε : ℝ) (multRank Γ) (by exact_mod_cast hε) hδ_le_ε4
        have h1mδ_pos : 0 < (1 - (δ : ℝ)) ^ (multRank Γ + 1) :=
          pow_pos (by linarith) _
        have hδ_posR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ₀
        have hd_posR : (0 : ℝ) < (d : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
        have hstep1 : ((δ : ℝ) / (2 * (d : ℝ) ^ d)) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) * (T₀.card : ℝ) ≤
            C_fam * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
          le_trans hP'card hP'upper
        have hstep2 : (T₀.card : ℝ) ≤
            ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * ((1 - (δ : ℝ)) ^ (multRank Γ + 1))⁻¹ *
            (C_fam * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := by
          have hmul_pos : 0 < ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * ((1 - (δ : ℝ)) ^ (multRank Γ + 1))⁻¹ :=
            mul_pos (div_pos (by positivity) hδ_posR) (inv_pos.mpr h1mδ_pos)
          have h := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hmul_pos)
          have hcancel :
              ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * ((1 - (δ : ℝ)) ^ (multRank Γ + 1))⁻¹ *
              (((δ : ℝ) / (2 * (d : ℝ) ^ d)) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) * (T₀.card : ℝ)) =
              (T₀.card : ℝ) := by
            have h1 : (δ : ℝ) ≠ 0 := ne_of_gt hδ_posR
            have h2 : (d : ℝ) ^ d ≠ 0 := ne_of_gt hd_posR
            have h3 : (1 - (δ : ℝ)) ^ (multRank Γ + 1) ≠ 0 := ne_of_gt h1mδ_pos
            field_simp
          rwa [hcancel] at h
        have hstep3 : (T₀.card : ℝ) ≤
            ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * Real.exp (((ε : ℝ) / 2) * ((multRank Γ : ℝ) + 1)) *
            (C_fam * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := by
          refine le_trans hstep2 ?_
          have hfac1 : 0 ≤ (2 * (d : ℝ) ^ d) / (δ : ℝ) := by positivity
          have hfac2 : 0 ≤ C_fam * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) :=
            mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRem hfac1) hfac2
        have hexp_comb :
            Real.exp (((ε : ℝ) / 2) * ((multRank Γ : ℝ) + 1)) *
            Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ)) =
            Real.exp ((ε : ℝ) / 2) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
        have hstep4 : (T₀.card : ℝ) ≤
            (((2 * (d : ℝ) ^ d) / (δ : ℝ)) * Real.exp ((ε : ℝ) / 2) * C_fam) *
            Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
          calc (T₀.card : ℝ)
              ≤ ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * Real.exp (((ε : ℝ) / 2) * ((multRank Γ : ℝ) + 1)) *
                (C_fam * Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := hstep3
            _ = ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * C_fam *
                (Real.exp (((ε : ℝ) / 2) * ((multRank Γ : ℝ) + 1)) *
                 Real.exp (((ε / 2 : ℚ) : ℝ) * (multRank Γ : ℝ))) := by ring
            _ = ((2 * (d : ℝ) ^ d) / (δ : ℝ)) * C_fam *
                (Real.exp ((ε : ℝ) / 2) * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) := by
                rw [hexp_comb]
            _ = (((2 * (d : ℝ) ^ d) / (δ : ℝ)) * Real.exp ((ε : ℝ) / 2) * C_fam) *
                Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by ring
        exact le_trans hstep4 (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _)))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by linarith [le_max_left (1 : ℝ) (((2 * (d : ℝ) ^ d) / (δ : ℝ)) * Real.exp ((ε : ℝ) / 2) * C_fam)]) (le_of_lt (Real.exp_pos _))
    -- From uniform bound on all finite subsets T₀ ⊆ cosetSolSet Γ a, deduce finiteness + ncard bound!
    have hcoset_fin : (cosetSolSet Γ a).Finite := by
      by_contra hinf
      let B : ℕ := Nat.ceil (C_eq * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))) + 1
      obtain ⟨T₀, hT₀sub, hT₀card⟩ := Set.Infinite.exists_subset_card_eq hinf B
      have hle := hfin_bound T₀ (fun y hy => hT₀sub hy)
      rw [hT₀card] at hle
      have hlt : C_eq * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) < (B : ℝ) := by
        have hceil := Nat.le_ceil (C_eq * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)))
        simp only [B, Nat.cast_add, Nat.cast_one]
        linarith
      linarith
    have hcoset_ncard : ((cosetSolSet Γ a).ncard : ℝ) ≤ C_eq * Real.exp ((ε : ℝ) * (multRank Γ : ℝ)) := by
      rw [Set.ncard_eq_toFinset_card _ hcoset_fin]
      exact hfin_bound hcoset_fin.toFinset (fun y hy => (Set.Finite.mem_toFinset hcoset_fin).mp hy)
    obtain ⟨hiff, hncard_eq⟩ := unitSolSet_ncard_eq_cosetSolSet Γ a
    exact ⟨hiff.mpr hcoset_fin, hncard_eq ▸ hcoset_ncard⟩

/-! ### C13 — Corollary 1.2 ($S$-Unit Equations: Inhomogeneous & Homogeneous Projective) -/

/-- **Corollary 1.2:** Both inhomogeneous and homogeneous
projective $S$-unit equations, proved directly from Theorem 1.1 + `DirichletSUnitRankInput`. -/
theorem corollary_1_2_s_unit_equations_proved
    (hDir : DirichletSUnitRankInput)
    {n : ℕ} (hn : 2 ≤ n) (hMT1 : UnitEquationBound n)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℚ) (hε : 0 < ε) :
    ∃ C_unit : ℝ, 1 ≤ C_unit ∧
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
          (s : ℕ), S.card ≤ s →
          (∀ a : Fin n → Kˣ,
            (unitSolSet (sUnitPowSubgroup K S n) a).Finite ∧
            ((unitSolSet (sUnitPowSubgroup K S n) a).ncard : ℝ) ≤
              C_unit * Real.exp ((ε : ℝ) * (s : ℝ))) ∧
          (∀ a : Fin (n + 1) → Kˣ,
            (homogSUnitSolSet K S a).Finite ∧
            ((homogSUnitSolSet K S a).ncard : ℝ) ≤
              C_unit * Real.exp ((ε : ℝ) * (s : ℝ))) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨C_eq, hCeq1, hCeq⟩ := hMT1 d hd (ε / (n : ℚ)) (div_pos hε hn_pos)
  let C_unit : ℝ := C_eq * Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ))
  have hCunit1 : 1 ≤ C_unit := by
    have hexp1 : 1 ≤ Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
      rw [Real.one_le_exp_iff]; positivity
    nlinarith
  refine ⟨C_unit, hCunit1, ?_⟩
  intro K _ _ hKd S s hSs
  have hSfin := hDir.finite_rank K S
  have hSrank := hDir.rank_le K d hd hKd S
  obtain ⟨hPfin, hPrank⟩ := multRank_pi_subgroup_le n (sUnitSubgroup K S) hSfin
  have hrank_bound : (multRank (sUnitPowSubgroup K S n) : ℝ) ≤ (n : ℝ) * ((d - 1 : ℕ) + (s : ℝ)) := by
    have hnat : multRank (sUnitPowSubgroup K S n) ≤ n * ((d - 1) + s) :=
      le_trans hPrank (Nat.mul_le_mul_left n (le_trans hSrank (Nat.add_le_add_left hSs _)))
    have hcast : (multRank (sUnitPowSubgroup K S n) : ℝ) ≤ ((n * ((d - 1) + s) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add] using hcast
  have hinhom : ∀ a : Fin n → Kˣ,
      (unitSolSet (sUnitPowSubgroup K S n) a).Finite ∧
      ((unitSolSet (sUnitPowSubgroup K S n) a).ncard : ℝ) ≤
        C_unit * Real.exp ((ε : ℝ) * (s : ℝ)) := by
    intro a
    obtain ⟨hfin, hcard⟩ := hCeq K hKd (sUnitPowSubgroup K S n) hPfin a
    refine ⟨hfin, le_trans hcard ?_⟩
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
    calc C_eq * Real.exp (((ε / (n : ℚ) : ℚ) : ℝ) * (multRank (sUnitPowSubgroup K S n) : ℝ))
        ≤ C_eq * (Real.exp ((ε : ℝ) * ((d - 1 : ℕ) : ℝ)) * Real.exp ((ε : ℝ) * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = C_unit * Real.exp ((ε : ℝ) * (s : ℝ)) := by simp [C_unit, mul_assoc]
  refine ⟨hinhom, ?_⟩
  -- Homogeneous projective classes [u_0 : ... : u_n] -> inhomogeneous via j ↦ u j.succ / u 0
  intro a
  let a' : Fin n → Kˣ := fun j => -(a j.succ / a 0)
  obtain ⟨hfin', hcard'⟩ := hinhom a'
  let normMap : ProjUnitTuple K n → (Fin n → Kˣ) :=
    Quotient.lift (fun u j => u j.succ / u 0) (by
      rintro u v ⟨c, hc⟩
      ext j
      simp only [hc j.succ, hc 0, Units.val_div_eq_div_val, Units.val_mul]
      have hc0 : (c : K) ≠ 0 := Units.ne_zero c
      field_simp)
  have hmaps : ∀ q ∈ homogSUnitSolSet K S a, normMap q ∈ unitSolSet (sUnitPowSubgroup K S n) a' := by
    rintro q ⟨u, rfl, huS, huSum, huND⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j _
      exact Subgroup.div_mem _ (huS j.succ) (huS 0)
    · change ∑ j : Fin n, (-(a j.succ / a 0) : Kˣ) * ((u j.succ / u 0 : Kˣ) : K) = 1
      have hterm : ∀ j : Fin n,
          ((-(a j.succ / a 0) : Kˣ) : K) * ((u j.succ / u 0 : Kˣ) : K) =
          -((a j.succ : K) * (u j.succ : K)) / ((a 0 : K) * (u 0 : K)) := by
        intro j
        simp only [Units.val_neg, Units.val_div_eq_div_val]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [Fin.sum_univ_succ] at huSum
      have hneg : -(∑ j : Fin n, (a j.succ : K) * (u j.succ : K)) = (a 0 : K) * (u 0 : K) := by
        linear_combination -huSum
      rw [hneg]
      exact div_self (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    · intro I hIne hInu hI0
      have hterm : ∀ j : Fin n,
          ((-(a j.succ / a 0) : Kˣ) : K) * ((u j.succ / u 0 : Kˣ) : K) =
          -((a j.succ : K) * (u j.succ : K)) / ((a 0 : K) * (u 0 : K)) := by
        intro j
        simp only [Units.val_neg, Units.val_div_eq_div_val]
        ring
      simp only [a', normMap, Quotient.lift_mk] at hI0
      simp_rw [hterm] at hI0
      rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div, neg_eq_zero, div_eq_zero_iff] at hI0
      rcases hI0 with hnum | hden
      · let I' : Finset (Fin (n + 1)) := I.image Fin.succ
        have hI'ne : I'.Nonempty := hIne.image _
        have hI'nu : I' ≠ Finset.univ := by
          intro htop
          have : (0 : Fin (n + 1)) ∈ I' := htop ▸ Finset.mem_univ 0
          rw [Finset.mem_image] at this
          obtain ⟨j, _, hj⟩ := this
          exact Fin.succ_ne_zero j hj
        apply huND I' hI'ne hI'nu
        rw [Finset.sum_image (fun x _ y _ h => Fin.succ_injective _ h)]
        exact hnum
      · exact absurd hden (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  have hinj : Set.InjOn normMap (homogSUnitSolSet K S a) := by
    rintro q₁ ⟨u₁, rfl, _, _, _⟩ q₂ ⟨u₂, rfl, _, _, _⟩ heq
    apply Quotient.sound
    refine ⟨u₁ 0 / u₂ 0, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [div_mul_cancel]
    · have hj := congrFun heq j
      simp only [normMap, Quotient.lift_mk] at hj
      have : u₁ j.succ = (u₁ 0 / u₂ 0) * u₂ j.succ := by
        apply Units.ext
        have hjK : (u₁ j.succ : K) / (u₁ 0 : K) = (u₂ j.succ : K) / (u₂ 0 : K) := by
          have := congrArg Units.val hj
          simpa [Units.val_div_eq_div_val] using this
        simp only [Units.val_mul, Units.val_div_eq_div_val]
        have hu1 : (u₁ 0 : K) ≠ 0 := Units.ne_zero _
        have hu2 : (u₂ 0 : K) ≠ 0 := Units.ne_zero _
        field_simp at hjK ⊢
        linear_combination hjK
      exact this
  have hfin : (homogSUnitSolSet K S a).Finite :=
    Set.Finite.of_finite_image (hfin'.subset (by rintro _ ⟨q, hq, rfl⟩; exact hmaps q hq)) hinj
  have hcard_le : (homogSUnitSolSet K S a).ncard ≤ (unitSolSet (sUnitPowSubgroup K S n) a').ncard := by
    classical
    rw [Set.ncard_eq_toFinset_card _ hfin, Set.ncard_eq_toFinset_card _ hfin']
    have hsub : hfin.toFinset.image normMap ⊆ hfin'.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact (Set.Finite.mem_toFinset hfin').mpr (hmaps q ((Set.Finite.mem_toFinset hfin).mp hq))
    have hinj' : Set.InjOn normMap (hfin.toFinset : Set (ProjUnitTuple K n)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      exact hinj ((Set.Finite.mem_toFinset hfin).mp hq₁) ((Set.Finite.mem_toFinset hfin).mp hq₂) heq
    calc hfin.toFinset.card
        = (hfin.toFinset.image normMap).card := (Finset.card_image_of_injOn hinj').symm
      _ ≤ hfin'.toFinset.card := Finset.card_le_card hsub
  exact ⟨hfin, le_trans (by exact_mod_cast hcard_le) hcard'⟩

/-! ### Isolated Nonempty Interface Examples -/

/-- **Isolated data examples:** Separate nonempty examples showing each abstract interface is
individually inhabited (with a nonempty point space for `OAI26TruncatedVojtaInput` and the full
torus closed of degree `1` for `ToricVarietyInterface`). -/
theorem isolated_data_examples_proved :
    (∃ v : OAI26TruncatedVojtaInput, ∃ V : v.VarietyData, Nonempty (v.Point V)) ∧
    (∀ n, 2 ≤ n → Nonempty (GlobalPrepANTInput n)) ∧
    (∀ n, ∃ t : ToricVarietyInterface n, t.IsZariskiClosed Set.univ ∧ t.projDeg Set.univ = 1) ∧
    (∀ n, ∃ H : ConnectedSubtorus n, (1 : ComplexTorus n) ∈ H.toSubgroup) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨{
      VarietyData := Unit
      Point := fun _ => Unit
      InBoundary := fun _ => ∅
      IsProperClosed := fun _ Z => Z = ∅
      resDeg := fun _ _ => 1
      rootDisc := fun _ _ => 0
      hL := fun _ _ => 0
      hA := fun _ _ => 0
      contactCount := fun _ _ => 0
      vojta_ineq := fun _ _ _ _ _ => ⟨∅, 1, le_rfl, rfl, Set.Subset.rfl, fun _ _ _ => by norm_num⟩
    }, (), ⟨()⟩⟩
  · intro n _
    exact ⟨{
      H := fun _ => 1
      H_ge_one := fun _ => le_rfl
      coordField := fun _ => ⊥
      rootDisc := fun _ => 0
      suppWeight := fun _ _ => 0
      suppWeight_mono := fun _ _ _ _ => le_rfl
      subfield_pigeonhole := fun d hd _ T₀ hT₀ =>
        ⟨⊥, T₀, Subset.rfl, hT₀, fun _ _ => rfl, by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ (Nat.one_le_cast.mpr hd)
          have hcard0 : (0 : ℝ) ≤ (T₀.card : ℝ) := Nat.cast_nonneg _
          nlinarith⟩
      disc_le_three_d_H := fun d _ _ _ _ _ => by positivity
      valuation_block_data := fun Γ _ _ _ P _ _ =>
        ⟨Empty, inferInstance, inferInstance, Empty.elim, fun _ => Empty.elim,
          fun ω => ω.elim, by
            have hbot : Submodule.span ℚ (Set.range (fun _ : P => (Empty.elim : Empty → Fin n → ℚ))) = ⊥ := by
              rw [Submodule.span_eq_bot]
              rintro _ ⟨_, rfl⟩
              ext ω; exact ω.elim
            rw [hbot, finrank_bot]
            exact Nat.zero_le _,
          fun _ _ => by rw [Finset.sum_eq_zero (fun ω _ => ω.elim)]; positivity,
          fun _ _ => by rw [Finset.sum_eq_zero (fun ω _ => ω.elim)]⟩
    }⟩
  · intro n
    refine ⟨{
      IsZariskiClosed := fun X => X = Set.univ
      projDeg := fun _ => 1
      eq_deg := fun D X _ hX _ _ =>
        ⟨0, Fin.elim0, Nat.zero_le _, by rw [hX]; ext y; simp⟩
      max_deg := fun D _ _ _ hD _ _ _ => one_le_pow₀ hD
    }, rfl, rfl⟩
  · intro n
    refine ⟨⟨⊥, fun k β hk h => by
      simp only [AddSubgroup.mem_bot] at h ⊢
      ext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left hk⟩, ?_⟩
    exact Subgroup.one_mem _

end ToricUnitEquations.Proofs
