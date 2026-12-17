/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ToricUnitEquations.Defs.Sumsets

/-!
# Near-Maximal Iterated Sumsets in Logarithmic Multiplicative Rank (Theorem 1.4)

Pure Mathlib deduction of the quantitative bounds of **Theorem 1.4 (`thm:sumsets`)**
directly from Theorem 1.1 (`UnitEquationBound`) with **zero extra hypotheses**
(algorithmic Turing-effectivity is outside scope; exact paper locations are tracked in
the claim map):
1. Ordered nontrivial additive energy: `E_h^{nt}(A) ≤ C_sum * N^{h - 1 + δ}`
2. Ordered total additive energy: `E_h(A) ≤ h! * N^h + C_sum * N^{h - 1 + δ}`
3. Iterated sumset lower bound: `|hA| ≥ C(N + h - 1, h) - (1/2) * C_sum * N^{h - 1 + δ}`
-/

namespace ToricUnitEquations

open scoped BigOperators
open Finset

namespace SumsetsAux

/-- Elementary monotonicity of finite products of nonnegative reals. -/
lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (huv a (Finset.mem_insert_self a s))
      (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
          (fun i hi => huv i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hu i (Finset.mem_insert_of_mem hi)))
      (le_trans (hu a (Finset.mem_insert_self a s)) (huv a (Finset.mem_insert_self a s)))

/-! ## Section 1: Multiplicative rank of `Γ_A` and `Γ^m` -/

/-- The subgroup `generatedRealSubgroup K A ≤ Kˣ` has finite multiplicative rank for any
finite subset `A : Finset ℝ`. -/
lemma finiteMultRank_generatedRealSubgroup (K : Subfield ℝ) (A : Finset ℝ) :
    FiniteMultRank (generatedRealSubgroup K A) := by
  classical
  let Γ := generatedRealSubgroup K A
  let Sset : Set Kˣ := {u : Kˣ | ((u : K) : ℝ) ∈ A}
  have hSfin : Sset.Finite := by
    have hinj : Function.Injective (fun u : Kˣ => ((u : K) : ℝ)) :=
      Subtype.val_injective.comp Units.val_injective
    exact (A.finite_toSet).preimage hinj.injOn
  have : Finite Sset := hSfin.to_subtype
  let gen : Set (QTensor Γ) :=
    (fun s : Sset => (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨s.1, Subgroup.subset_closure s.2⟩ : Γ)) ''
      Set.univ
  have hgen_fin : gen.Finite := Set.finite_univ.image _
  have hspan_top : Submodule.span ℚ gen = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorProduct.inductionOn x ?_ (fun a b ha hb => Submodule.add_mem _ ha hb)
    intro q g
    have h1 : (1 : ℚ) ⊗ₜ[ℤ] g ∈ Submodule.span ℚ gen := by
      rcases g with ⟨u, hu⟩
      have hclosure : ∀ v (hv : v ∈ Γ),
          (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (⟨v, hv⟩ : Γ) ∈ Submodule.span ℚ gen := by
        intro v hv
        refine Subgroup.closure_induction (k := Sset) ?_ ?_ ?_ ?_ hv
        · intro s hs
          exact Submodule.subset_span ⟨⟨s, hs⟩, trivial, rfl⟩
        · have hzero : Additive.ofMul (⟨1, Γ.one_mem⟩ : Γ) = 0 := rfl
          rw [hzero, TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        · intro a b ha hb iha ihb
          have hadd : Additive.ofMul (⟨a * b, Γ.mul_mem ha hb⟩ : Γ) =
              Additive.ofMul (⟨a, ha⟩ : Γ) + Additive.ofMul (⟨b, hb⟩ : Γ) := rfl
          rw [hadd, TensorProduct.tmul_add]
          exact Submodule.add_mem _ iha ihb
        · intro a ha iha
          have hneg : Additive.ofMul (⟨a⁻¹, Γ.inv_mem ha⟩ : Γ) =
              -Additive.ofMul (⟨a, ha⟩ : Γ) := rfl
          rw [hneg, TensorProduct.tmul_neg]
          exact Submodule.neg_mem _ iha
      exact hclosure u hu
    have hsmul : q • ((1 : ℚ) ⊗ₜ[ℤ] g) = q ⊗ₜ[ℤ] g := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hsmul]
    exact Submodule.smul_mem _ q h1
  rw [FiniteMultRank]
  refine Module.Finite.of_fg_top ?_
  rw [← hspan_top]
  exact Submodule.fg_span hgen_fin

/-- `ℚ`-linear equivalence `QTensor (Γ^m) ≃ₗ[ℚ] (Fin m → QTensor Γ)`. -/
noncomputable def qTensorPiEquiv {G : Type*} [CommGroup G] (Γ : Subgroup G) (m : ℕ) :
    QTensor (Subgroup.pi Set.univ (fun _ : Fin m => Γ)) ≃ₗ[ℚ] (Fin m → QTensor Γ) := by
  classical
  let Γm := Subgroup.pi Set.univ (fun _ : Fin m => Γ)
  let proj : Fin m → (Additive Γm →+ Additive Γ) := fun i =>
    { toFun := fun g => Additive.ofMul ⟨(Additive.toMul g).1 i, (Additive.toMul g).2 i trivial⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let emb : Fin m → (Additive Γ →+ Additive Γm) := fun i =>
    { toFun := fun g =>
        Additive.ofMul ⟨Function.update (1 : Fin m → G) i (Additive.toMul g).1, by
          intro j _
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]⟩
      map_zero' := by
        apply Additive.toMul.injective
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp
      map_add' := fun x y => by
        apply Additive.toMul.injective
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji] }
  let mapProj : Fin m → (QTensor Γm →ₗ[ℚ] QTensor Γ) := fun i =>
    TensorProduct.AlgebraTensorModule.map LinearMap.id (proj i).toIntLinearMap
  let mapEmb : Fin m → (QTensor Γ →ₗ[ℚ] QTensor Γm) := fun i =>
    TensorProduct.AlgebraTensorModule.map LinearMap.id (emb i).toIntLinearMap
  let toLin : QTensor Γm →ₗ[ℚ] (Fin m → QTensor Γ) := LinearMap.pi mapProj
  let invLin : (Fin m → QTensor Γ) →ₗ[ℚ] QTensor Γm :=
    ∑ i : Fin m, (mapEmb i).comp (LinearMap.proj i)
  have hproj_emb_same : ∀ (j : Fin m) (x : QTensor Γ), mapProj j (mapEmb j x) = x := by
    intro j x
    refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [ha, hb])
    intro q g
    simp only [mapProj, mapEmb, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply]
    congr 1
    apply Additive.toMul.injective
    apply Subtype.ext
    simp [proj, emb]
  have hproj_emb_ne : ∀ (j i : Fin m), j ≠ i → ∀ (x : QTensor Γ), mapProj j (mapEmb i x) = 0 := by
    intro j i hji x
    refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [ha, hb])
    intro q g
    simp only [mapProj, mapEmb, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply]
    have hzero : proj j (emb i g) = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      simp [proj, emb, Function.update_of_ne hji]
    show q ⊗ₜ[ℤ] (proj j (emb i g)) = 0
    rw [hzero, TensorProduct.tmul_zero]
  refine LinearEquiv.ofLinearMap toLin invLin ?_ ?_
  · apply LinearMap.ext
    intro f
    ext j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
    rw [Finset.sum_eq_single j]
    · exact hproj_emb_same j (f j)
    · intro i _ hij
      exact hproj_emb_ne j i (Ne.symm hij) (f i)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · apply LinearMap.ext
    intro x
    refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb ⊢
      rw [map_add, map_add, ha, hb])
    intro q g
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin, LinearMap.sum_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, mapProj, mapEmb,
      TensorProduct.AlgebraTensorModule.map_tmul]
    rw [← TensorProduct.tmul_sum]
    congr 1
    apply Additive.toMul.injective
    ext j
    have hsum : ∀ (S : Finset (Fin m)),
        (Additive.toMul (∑ i ∈ S, emb i (proj i g))).1 j =
          if j ∈ S then (Additive.toMul g).1 j else 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        show (Additive.toMul (emb a (proj a g))).1 j *
            (Additive.toMul (∑ i ∈ s, emb i (proj i g))).1 j = _
        rw [ih]
        by_cases hja : j = a
        · subst hja; simp [emb, proj, ha]
        · simp [emb, proj, hja]
    simpa using hsum Finset.univ

lemma finiteMultRank_pi {G : Type*} [CommGroup G] (Γ : Subgroup G) (m : ℕ)
    (hΓ : FiniteMultRank Γ) :
    FiniteMultRank (Subgroup.pi Set.univ (fun _ : Fin m => Γ)) := by
  have : Module.Finite ℚ (QTensor Γ) := hΓ
  exact Module.Finite.equiv (qTensorPiEquiv Γ m).symm

lemma multRank_pi_eq {G : Type*} [CommGroup G] (Γ : Subgroup G) (m : ℕ)
    (hΓ : FiniteMultRank Γ) :
    multRank (Subgroup.pi Set.univ (fun _ : Fin m => Γ)) = m * multRank Γ := by
  have : Module.Finite ℚ (QTensor Γ) := hΓ
  unfold multRank
  rw [(qTensorPiEquiv Γ m).finrank_eq, Module.finrank_pi_fintype]
  simp

/-! ## Section 2: Trivial additive energy `≤ h! * N^h` and sumset lower bound (Part 2) -/

/-- Two tuples `a, b : Fin h → α` with equal multisets differ by a permutation of `Fin h`. -/
lemma multiset_eq_exists_perm {α : Type*} [DecidableEq α] {h : ℕ}
    {a b : Fin h → α} (heq : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ σ : Equiv.Perm (Fin h), b = a ∘ σ := by
  classical
  have hcount : ∀ x : α,
      (Finset.univ.filter (fun i : Fin h => a i = x)).card =
      (Finset.univ.filter (fun i : Fin h => b i = x)).card := by
    intro x
    have h1 := congrArg (Multiset.count x) heq
    have hma : ∀ f : Fin h → α,
        Multiset.count x (Finset.univ.val.map f) =
          (Finset.univ.filter (fun i : Fin h => f i = x)).card := by
      intro f
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      show (Multiset.filter (fun i : Fin h => x = f i) Finset.univ.val).card =
        (Finset.univ.filter (fun i : Fin h => f i = x)).card
      simp only [eq_comm]
      rfl
    rw [hma a, hma b] at h1
    exact h1
  let e : ∀ x : α,
      {i : Fin h // b i = x} ≃ {j : Fin h // a j = x} := fun x =>
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      exact (hcount x).symm)
  let fwd : Fin h → Fin h := fun i => (e (b i) ⟨i, rfl⟩).1
  let bwd : Fin h → Fin h := fun j => ((e (a j)).symm ⟨j, rfl⟩).1
  have hfwd_eq : ∀ i, a (fwd i) = b i := fun i => (e (b i) ⟨i, rfl⟩).2
  have hbwd_eq : ∀ j, b (bwd j) = a j := fun j => ((e (a j)).symm ⟨j, rfl⟩).2
  have hleft : Function.LeftInverse bwd fwd := by
    intro i
    have aux : ∀ (x : α) (hx : a (fwd i) = x), x = b i →
        ((e x).symm ⟨fwd i, hx⟩).1 = i := by
      rintro _ hx rfl
      have hsub : (⟨fwd i, hx⟩ : {j : Fin h // a j = b i}) = e (b i) ⟨i, rfl⟩ := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    exact aux (a (fwd i)) rfl (hfwd_eq i)
  have hright : Function.RightInverse bwd fwd := by
    intro j
    have aux : ∀ (x : α) (hx : b (bwd j) = x), x = a j →
        (e x ⟨bwd j, hx⟩).1 = j := by
      rintro _ hx rfl
      have hsub : (⟨bwd j, hx⟩ : {i : Fin h // b i = a j}) = (e (a j)).symm ⟨j, rfl⟩ :=
        Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    exact aux (b (bwd j)) rfl (hbwd_eq j)
  refine ⟨⟨fwd, bwd, hleft, hright⟩, ?_⟩
  ext i
  exact (hfwd_eq i).symm

/-- Trivial additive energy is at most `h! * |A|^h`. -/
lemma trivial_additiveEnergy_le (h : ℕ) (A : Finset ℝ) :
    ((additiveEnergySet h A).filter
      (fun p => Finset.univ.val.map p.1 = Finset.univ.val.map p.2)).card ≤
      Nat.factorial h * A.card ^ h := by
  classical
  let dom := (Fintype.piFinset (fun _ : Fin h => A)) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin h)))
  let φ : (Fin h → ℝ) × Equiv.Perm (Fin h) → (Fin h → ℝ) × (Fin h → ℝ) :=
    fun p => (p.1, p.1 ∘ p.2)
  have hsub : (additiveEnergySet h A).filter
      (fun p => Finset.univ.val.map p.1 = Finset.univ.val.map p.2) ⊆ dom.image φ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hE, hmult⟩
    rcases Finset.mem_filter.mp hE with ⟨hprod, _⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, _⟩
    rcases multiset_eq_exists_perm hmult with ⟨σ, hσ⟩
    refine Finset.mem_image.mpr ⟨(p.1, σ), Finset.mem_product.mpr ⟨ha, Finset.mem_univ σ⟩, ?_⟩
    exact Prod.ext rfl hσ.symm
  calc ((additiveEnergySet h A).filter
        (fun p => Finset.univ.val.map p.1 = Finset.univ.val.map p.2)).card
      ≤ (dom.image φ).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = (Fintype.piFinset (fun _ : Fin h => A)).card * Fintype.card (Equiv.Perm (Fin h)) := by
        simp [dom]
    _ = A.card ^ h * Nat.factorial h := by
        simp [Fintype.card_piFinset, Fintype.card_perm]
    _ = Nat.factorial h * A.card ^ h := Nat.mul_comm _ _

/-- Total additive energy splits as trivial + nontrivial. -/
lemma additiveEnergy_le_trivial_add_nontrivial (h : ℕ) (A : Finset ℝ) :
    additiveEnergy h A ≤ Nat.factorial h * A.card ^ h + nontrivialAdditiveEnergy h A := by
  classical
  have hsplit : ((additiveEnergySet h A).filter
      (fun p => Finset.univ.val.map p.1 = Finset.univ.val.map p.2)).card +
      ((additiveEnergySet h A).filter
      (fun p => Finset.univ.val.map p.1 ≠ Finset.univ.val.map p.2)).card =
      (additiveEnergySet h A).card := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not
      (s := additiveEnergySet h A)
      (p := fun p => Finset.univ.val.map p.1 = Finset.univ.val.map p.2)
  have htriv := trivial_additiveEnergy_le h A
  unfold additiveEnergy nontrivialAdditiveEnergy nontrivialAdditiveEnergySet
  omega

/-- **Part (2) of Theorem 1.4 from Part (1)**:
For any `A : Finset ℝ` with `1 ≤ A.card` and any `h : ℕ`,
`C(|A| + h - 1, h) - (1/2) * E_h^{nt}(A) ≤ |hA|`. -/
lemma iteratedSumset_card_lower_bound (h : ℕ) (A : Finset ℝ) (_hA : 1 ≤ A.card) :
    (Nat.choose (A.card + h - 1) h : ℝ) - (1 / 2 : ℝ) * (nontrivialAdditiveEnergy h A : ℝ) ≤
      ((iteratedSumset h A).card : ℝ) := by
  classical
  let symSum : Sym A h → ℝ := fun m => (m.1.map Subtype.val).sum
  let ord : Sym A h → (Fin h → ℝ) := fun m =>
    let L := m.1.toList
    have hlen : h = L.length := by rw [Multiset.length_toList]; exact m.2.symm
    fun i : Fin h => (L.get (i.cast hlen)).1
  have hord_mem : ∀ (m : Sym A h) (i : Fin h), ord m i ∈ A := fun m i =>
    ((m.1.toList).get (i.cast (by rw [Multiset.length_toList]; exact m.2.symm))).2
  have hord_multiset : ∀ (m : Sym A h), Finset.univ.val.map (ord m) = m.1.map Subtype.val := by
    intro m
    let L := m.1.toList
    have hlen : h = L.length := by rw [Multiset.length_toList]; exact m.2.symm
    have hcoe : (Finset.univ : Finset (Fin h)).val = (List.finRange h : Multiset (Fin h)) := rfl
    rw [hcoe, Multiset.map_coe, ← List.ofFn_eq_map]
    have hofFn : List.ofFn (ord m) = L.map Subtype.val := by
      refine List.ext_get (by simp [hlen]) ?_
      intro i hi1 hi2
      simp [ord, L]
    rw [hofFn, ← Multiset.map_coe, Multiset.coe_toList]
  have hord_sum : ∀ (m : Sym A h), ∑ i : Fin h, ord m i = symSum m := by
    intro m
    show (Finset.univ.val.map (ord m)).sum = (m.1.map Subtype.val).sum
    rw [hord_multiset m]
  have hord_inj : Function.Injective ord := by
    intro m₁ m₂ heq
    have h1 : m₁.1.map Subtype.val = m₂.1.map Subtype.val := by
      rw [← hord_multiset m₁, ← hord_multiset m₂, heq]
    exact Subtype.ext (Multiset.map_injective Subtype.val_injective h1)
  have hsymSum_mem : ∀ m : Sym A h, symSum m ∈ iteratedSumset h A := by
    intro m
    refine Finset.mem_image.mpr ⟨ord m, ?_, hord_sum m⟩
    exact Fintype.mem_piFinset.mpr (hord_mem m)
  let fib : ℝ → Finset (Sym A h) := fun s => Finset.univ.filter (fun m : Sym A h => symSum m = s)
  have hfib_pos : ∀ s ∈ iteratedSumset h A, 1 ≤ (fib s).card := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
    have ha_mem : ∀ i : Fin h, a i ∈ A := Fintype.mem_piFinset.mp ha
    let m : Sym A h := ⟨Finset.univ.val.map (fun i => (⟨a i, ha_mem i⟩ : A)), by simp⟩
    have hm : m ∈ fib (∑ i : Fin h, a i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show (Multiset.map Subtype.val (Multiset.map (fun i : Fin h => (⟨a i, ha_mem i⟩ : A))
        Finset.univ.val)).sum = ∑ i : Fin h, a i
      rw [Multiset.map_map]
      rfl
    exact Finset.card_pos.mpr ⟨m, hm⟩
  have hsum_fib : ∑ s ∈ iteratedSumset h A, (fib s).card = Fintype.card (Sym A h) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext m
      simp only [Finset.mem_biUnion, fib, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨symSum m, hsymSum_mem m, rfl⟩
    · intro s₁ _ s₂ _ hne
      show Disjoint (fib s₁) (fib s₂)
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have h1 : symSum m = s₁ := (Finset.mem_filter.mp hm₁).2
      have h2 : symSum m = s₂ := (Finset.mem_filter.mp hm₂).2
      exact hne (h1.symm.trans h2)
  have hcard_sym : Fintype.card (Sym A h) = Nat.choose (A.card + h - 1) h := by
    rw [Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.multichoose_eq]
  let distPairs : Finset (Sym A h × Sym A h) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ symSum p.1 = symSum p.2)
  have hdist_card : distPairs.card =
      ∑ s ∈ iteratedSumset h A, (fib s).card * ((fib s).card - 1) := by
    have hbiUnion : distPairs =
        (iteratedSumset h A).biUnion (fun s => (fib s ×ˢ fib s).filter (fun p => p.1 ≠ p.2)) := by
      ext ⟨m₁, m₂⟩
      simp only [distPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, fib]
      constructor
      · rintro ⟨hne, hsum⟩
        exact ⟨symSum m₁, hsymSum_mem m₁, ⟨rfl, hsum.symm⟩, hne⟩
      · rintro ⟨s, _, ⟨h1, h2⟩, hne⟩
        exact ⟨hne, h1.trans h2.symm⟩
    rw [hbiUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      have hdiag : ((fib s ×ˢ fib s).filter (fun p => p.1 = p.2)).card = (fib s).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p₁ hp₁ p₂ hp₂ h1
          have e1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
          have e2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h1 (e1.symm.trans (h1.trans e2))
        · intro m hm
          exact ⟨(m, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, rfl⟩, rfl⟩
      have hadd := Finset.card_filter_add_card_filter_not
        (s := fib s ×ˢ fib s) (p := fun p => p.1 = p.2)
      rw [hdiag, Finset.card_product] at hadd
      have hmul : (fib s).card * ((fib s).card - 1) = (fib s).card * (fib s).card - (fib s).card := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hmul]
      have hneq_eq : ((fib s ×ˢ fib s).filter (fun p => p.1 ≠ p.2)).card =
          ((fib s ×ˢ fib s).filter (fun p => ¬ p.1 = p.2)).card := rfl
      rw [hneq_eq]
      omega
    · intro s₁ _ s₂ _ hne
      show Disjoint ((fib s₁ ×ˢ fib s₁).filter (fun p => p.1 ≠ p.2))
        ((fib s₂ ×ˢ fib s₂).filter (fun p => p.1 ≠ p.2))
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 : symSum p.1 = s₁ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : symSum p.1 = s₂ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
      exact hne (h1.symm.trans h2)
  have hdist_le_nt : distPairs.card ≤ nontrivialAdditiveEnergy h A := by
    refine Finset.card_le_card_of_injOn (fun p => (ord p.1, ord p.2)) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hne, hsum⟩
      simp only [nontrivialAdditiveEnergySet, additiveEnergySet, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨⟨hord_mem p.1, hord_mem p.2⟩, by rw [hord_sum, hord_sum, hsum]⟩, ?_⟩
      intro hmeq
      apply hne
      rw [hord_multiset, hord_multiset] at hmeq
      exact Subtype.ext (Multiset.map_injective Subtype.val_injective hmeq)
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext (hord_inj h1) (hord_inj h2)
  have hnat_ineq : 2 * (Fintype.card (Sym A h) - (iteratedSumset h A).card) ≤
      nontrivialAdditiveEnergy h A := by
    have hsum_sub : ∑ s ∈ iteratedSumset h A, ((fib s).card - 1) =
        Fintype.card (Sym A h) - (iteratedSumset h A).card := by
      have h1 : ∑ s ∈ iteratedSumset h A, ((fib s).card - 1 + 1) =
          ∑ s ∈ iteratedSumset h A, (fib s).card :=
        Finset.sum_congr rfl (fun s hs => Nat.sub_add_cancel (hfib_pos s hs))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_fib] at h1
      omega
    have h2 : 2 * ∑ s ∈ iteratedSumset h A, ((fib s).card - 1) ≤
        ∑ s ∈ iteratedSumset h A, (fib s).card * ((fib s).card - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun s hs => ?_)
      have hc := hfib_pos s hs
      rcases hc.eq_or_lt with h1 | h2
      · rw [← h1]; simp
      · exact Nat.mul_le_mul_right _ h2
    rw [hsum_sub] at h2
    exact h2.trans (hdist_card ▸ hdist_le_nt)
  have hle_card : (iteratedSumset h A).card ≤ Fintype.card (Sym A h) := by
    calc (iteratedSumset h A).card
        = ∑ _s ∈ iteratedSumset h A, 1 := by simp
      _ ≤ ∑ s ∈ iteratedSumset h A, (fib s).card := Finset.sum_le_sum (fun s hs => hfib_pos s hs)
      _ = Fintype.card (Sym A h) := hsum_fib
  have hreal : (2 : ℝ) * ((Nat.choose (A.card + h - 1) h : ℝ) - ((iteratedSumset h A).card : ℝ)) ≤
      (nontrivialAdditiveEnergy h A : ℝ) := by
    rw [← hcard_sym]
    have hcast : ((2 * (Fintype.card (Sym A h) - (iteratedSumset h A).card) : ℕ) : ℝ) ≤
        (nontrivialAdditiveEnergy h A : ℝ) := by exact_mod_cast hnat_ineq
    rw [Nat.cast_mul, Nat.cast_sub hle_card] at hcast
    simpa using hcast
  linarith

/-! ## Section 3: Minimal vanishing partitions -/

/-- A partition `P` of `S` into nonempty minimal vanishing blocks for `z : ι → ℝ`. -/
def IsMinVanishingPartition {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℝ) (P : Finset (Finset ι)) : Prop :=
  (P : Set (Finset ι)).PairwiseDisjoint id ∧
  P.biUnion id = S ∧
  ∀ B ∈ P, B.Nonempty ∧ ∑ i ∈ B, z i = 0 ∧
    ∀ I : Finset ι, I ⊆ B → I.Nonempty → I ≠ B → ∑ i ∈ I, z i ≠ 0

/-- Every finite zero-sum family of nonzero reals admits a minimal vanishing partition. -/
lemma exists_minVanishingPartition {ι : Type*} [DecidableEq ι]
    (z : ι → ℝ) :
    ∀ (k : ℕ) (S : Finset ι), S.card ≤ k →
      (∀ i ∈ S, z i ≠ 0) → ∑ i ∈ S, z i = 0 →
      ∃ P : Finset (Finset ι), IsMinVanishingPartition S z P := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS
    exact ⟨∅, by simp [IsMinVanishingPartition]⟩
  | succ k ih =>
    intro S hcard hnz hsum
    by_cases hSe : S = ∅
    · subst hSe
      exact ⟨∅, by simp [IsMinVanishingPartition]⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      let cands : Finset (Finset ι) := S.powerset.filter (fun B => B.Nonempty ∧ ∑ i ∈ B, z i = 0)
      have hcands_ne : cands.Nonempty :=
        ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hSne, hsum⟩⟩
      obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image cands Finset.card hcands_ne
      rcases Finset.mem_filter.mp hBmem with ⟨hBpow, hBne, hBsum⟩
      have hBsub : B ⊆ S := Finset.mem_powerset.mp hBpow
      have hB_min : ∀ I : Finset ι, I ⊆ B → I.Nonempty → I ≠ B → ∑ i ∈ I, z i ≠ 0 := by
        intro I hIB hIne hIneq hIsum
        have hImem : I ∈ cands :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hIB.trans hBsub), hIne, hIsum⟩
        have hle := hBmin I hImem
        have hlt : I.card < B.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIB, hIneq⟩)
        omega
      let S' := S \ B
      have hS'_card : S'.card ≤ k := by
        have h1 : S'.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hBsub
        have h2 : 1 ≤ B.card := hBne.card_pos
        omega
      have hS'_nz : ∀ i ∈ S', z i ≠ 0 := fun i hi => hnz i (Finset.mem_sdiff.mp hi).1
      have hS'_sum : ∑ i ∈ S', z i = 0 := by
        have hadd := Finset.sum_sdiff hBsub (f := z)
        linarith
      rcases ih S' hS'_card hS'_nz hS'_sum with ⟨P', hP'disj, hP'union, hP'blocks⟩
      have hB_not_in_P' : B ∉ P' := by
        intro hBin
        rcases hBne with ⟨x, hx⟩
        have hxS' : x ∈ S' := by
          rw [← hP'union]
          exact Finset.mem_biUnion.mpr ⟨B, hBin, hx⟩
        exact (Finset.mem_sdiff.mp hxS').2 hx
      refine ⟨insert B P', ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hB_not_in_P']
        refine ⟨hP'disj, fun C hC => ?_⟩
        show Disjoint B C
        rw [Finset.disjoint_left]
        intro x hxB hxC
        have hxS' : x ∈ S' := by
          rw [← hP'union]
          exact Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩
        exact (Finset.mem_sdiff.mp hxS').2 hxB
      · rw [Finset.biUnion_insert, id_eq, hP'union]
        exact Finset.union_sdiff_of_subset hBsub
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hCP'
        · exact ⟨hBne, hBsum, hB_min⟩
        · exact hP'blocks C hCP'

/-- Pushing `Finset.univ.val` forward along an equivalence of finite types preserves `univ.val`. -/
lemma multiset_map_equiv_univ {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → γ) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  classical
  ext x
  rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  show (Finset.univ.filter (fun a : α => x = f (e a))).card =
    (Finset.univ.filter (fun b : β => x = f b)).card
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · intro a₁ _ a₂ _ h; exact e.injective h
  · intro b hb
    exact ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩

/-- For a nontrivial tuple `(a, b)` of positive reals, any minimal vanishing partition `P`
of `Fin (2 * h)` for `z = (+a, -b)` satisfies `1 ≤ P.card ≤ h - 1` and `∀ B ∈ P, 2 ≤ B.card`. -/
lemma partition_block_count_le {h : ℕ} (hh : 2 ≤ h)
    {a b : Fin h → ℝ} (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i)
    (hnt : Finset.univ.val.map a ≠ Finset.univ.val.map b)
    (P : Finset (Finset (Fin (2 * h))))
    (hP : IsMinVanishingPartition Finset.univ
      (fun i : Fin (2 * h) =>
        if hi : i.1 < h then a ⟨i.1, hi⟩ else -b ⟨i.1 - h, by omega⟩) P) :
    (∀ B ∈ P, 2 ≤ B.card) ∧ 1 ≤ P.card ∧ P.card ≤ h - 1 := by
  classical
  let z : Fin (2 * h) → ℝ := fun i =>
    if hi : i.1 < h then a ⟨i.1, hi⟩ else -b ⟨i.1 - h, by omega⟩
  have hz_ne : ∀ i : Fin (2 * h), z i ≠ 0 := by
    intro i; dsimp [z]
    split_ifs with hi
    · exact ne_of_gt (ha_pos _)
    · exact neg_ne_zero.mpr (ne_of_gt (hb_pos _))
  rcases hP with ⟨hdisj, hunion, hblocks⟩
  have hge2 : ∀ B ∈ P, 2 ≤ B.card := by
    intro B hB
    rcases hblocks B hB with ⟨hBne, hBsum, _⟩
    by_contra hlt
    have hcard1 : B.card = 1 := by have := hBne.card_pos; omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨i, rfl⟩
    simp only [Finset.sum_singleton] at hBsum
    exact hz_ne i hBsum
  have hP_pos : 1 ≤ P.card := by
    by_contra h0
    have hPe : P = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hPe, Finset.biUnion_empty] at hunion
    have : (⟨0, by omega⟩ : Fin (2 * h)) ∈ (Finset.univ : Finset (Fin (2 * h))) := Finset.mem_univ _
    rw [← hunion] at this
    exact Finset.notMem_empty _ this
  have hsum_cards : ∑ B ∈ P, B.card = 2 * h := by
    have h1 := Finset.card_biUnion (s := P) (t := id) (fun B₁ h₁ B₂ h₂ hne => hdisj h₁ h₂ hne)
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hex3 : ∃ B ∈ P, 3 ≤ B.card := by
    by_contra hall2
    push Not at hall2
    have hcard2 : ∀ B ∈ P, B.card = 2 := fun B hB => by
      have h1 := hge2 B hB; have h2 := hall2 B hB; omega
    have hpair : ∀ B ∈ P, ∃ (i j : Fin h),
        B = {⟨i.1, by omega⟩, ⟨j.1 + h, by omega⟩} ∧ a i = b j := by
      intro B hB
      rcases Finset.card_eq_two.mp (hcard2 B hB) with ⟨u, v, huv, rfl⟩
      have hsum : z u + z v = 0 := by
        simpa [Finset.sum_pair huv] using (hblocks _ hB).2.1
      by_cases hu : u.1 < h <;> by_cases hv : v.1 < h
      · simp only [z, hu, hv, ↓reduceDIte] at hsum
        linarith [ha_pos ⟨u.1, hu⟩, ha_pos ⟨v.1, hv⟩]
      · simp only [z, hu, hv, ↓reduceDIte] at hsum
        refine ⟨⟨u.1, hu⟩, ⟨v.1 - h, by omega⟩, ?_, by linarith⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · left; exact Fin.ext rfl
          · right; exact Fin.ext (by dsimp; omega)
        · rintro (rfl | rfl)
          · left; exact Fin.ext rfl
          · right; exact Fin.ext (by dsimp; omega)
      · simp only [z, hu, hv, ↓reduceDIte] at hsum
        refine ⟨⟨v.1, hv⟩, ⟨u.1 - h, by omega⟩, ?_, by linarith⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · right; exact Fin.ext (by dsimp; omega)
          · left; exact Fin.ext rfl
        · rintro (rfl | rfl)
          · right; exact Fin.ext rfl
          · left; exact Fin.ext (by dsimp; omega)
      · simp only [z, hu, hv, ↓reduceDIte] at hsum
        linarith [hb_pos ⟨u.1 - h, by omega⟩, hb_pos ⟨v.1 - h, by omega⟩]
    choose iOf jOf hBeq hab using fun B (hB : B ∈ P) => hpair B hB
    have hPcard_eq : P.card = h := by
      have : ∑ B ∈ P, B.card = ∑ _B ∈ P, 2 := Finset.sum_congr rfl (fun B hB => hcard2 B hB)
      rw [hsum_cards, Finset.sum_const, smul_eq_mul] at this
      omega
    have hmem_left : ∀ (S : Finset (Fin (2 * h))) (i j : Fin h),
        S = {⟨i.1, by omega⟩, ⟨j.1 + h, by omega⟩} → (⟨i.1, by omega⟩ : Fin (2 * h)) ∈ S := by
      rintro _ i j rfl; simp
    have hmem_right : ∀ (S : Finset (Fin (2 * h))) (i j : Fin h),
        S = {⟨i.1, by omega⟩, ⟨j.1 + h, by omega⟩} → (⟨j.1 + h, by omega⟩ : Fin (2 * h)) ∈ S := by
      rintro _ i j rfl; simp
    have hi_inj : Function.Injective (fun B : {B // B ∈ P} => iOf B.1 B.2) := by
      rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ heq
      apply Subtype.ext
      by_contra hne
      have hm1 : (⟨(iOf B₁ h₁).1, by omega⟩ : Fin (2 * h)) ∈ B₁ :=
        hmem_left B₁ (iOf B₁ h₁) (jOf B₁ h₁) (hBeq B₁ h₁)
      have hm2 : (⟨(iOf B₂ h₂).1, by omega⟩ : Fin (2 * h)) ∈ B₂ :=
        hmem_left B₂ (iOf B₂ h₂) (jOf B₂ h₂) (hBeq B₂ h₂)
      have hm2' : (⟨(iOf B₁ h₁).1, by omega⟩ : Fin (2 * h)) ∈ B₂ := by
        simpa [heq] using hm2
      exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne) hm1 hm2'
    have hj_inj : Function.Injective (fun B : {B // B ∈ P} => jOf B.1 B.2) := by
      rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ heq
      apply Subtype.ext
      by_contra hne
      have hm1 : (⟨(jOf B₁ h₁).1 + h, by omega⟩ : Fin (2 * h)) ∈ B₁ :=
        hmem_right B₁ (iOf B₁ h₁) (jOf B₁ h₁) (hBeq B₁ h₁)
      have hm2 : (⟨(jOf B₂ h₂).1 + h, by omega⟩ : Fin (2 * h)) ∈ B₂ :=
        hmem_right B₂ (iOf B₂ h₂) (jOf B₂ h₂) (hBeq B₂ h₂)
      have hm2' : (⟨(jOf B₁ h₁).1 + h, by omega⟩ : Fin (2 * h)) ∈ B₂ := by
        simpa [heq] using hm2
      exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne) hm1 hm2'
    have hcard_P_fin : Fintype.card {B // B ∈ P} = Fintype.card (Fin h) := by
      rw [Fintype.card_coe, Fintype.card_fin, hPcard_eq]
    let ei : {B // B ∈ P} ≃ Fin h :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi_inj, hcard_P_fin⟩)
    let ej : {B // B ∈ P} ≃ Fin h :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hj_inj, hcard_P_fin⟩)
    have hmeq : Finset.univ.val.map a = Finset.univ.val.map b := by
      rw [← multiset_map_equiv_univ ei a, ← multiset_map_equiv_univ ej b]
      congr 1
      ext B
      exact hab B.1 B.2
    exact hnt hmeq
  rcases hex3 with ⟨B₀, hB₀P, hB₀3⟩
  have hsum_ge : 3 + 2 * (P.card - 1) ≤ ∑ B ∈ P, B.card := by
    rw [← Finset.add_sum_erase _ _ hB₀P]
    have herase : 2 * (P.card - 1) ≤ ∑ B ∈ P.erase B₀, B.card := by
      calc 2 * (P.card - 1)
          = (P.erase B₀).card * 2 := by rw [Finset.card_erase_of_mem hB₀P]; ring
        _ = ∑ _B ∈ P.erase B₀, 2 := by simp
        _ ≤ ∑ B ∈ P.erase B₀, B.card :=
            Finset.sum_le_sum (fun B hB => hge2 B (Finset.mem_of_mem_erase hB))
    omega
  refine ⟨hge2, hP_pos, ?_⟩
  omega

/-! ## Section 4: Per-partition fiber cardinality bound -/

/-- Signed vector `z(a, b) = (+a, -b)` on `Fin (2 * h)`. -/
noncomputable def zVec (h : ℕ) (p : (Fin h → ℝ) × (Fin h → ℝ)) (i : Fin (2 * h)) : ℝ :=
  if hi : i.1 < h then p.1 ⟨i.1, hi⟩ else -p.2 ⟨i.1 - h, by omega⟩

/-- Unsigned vector `|z(a, b)| = (a, b)` on `Fin (2 * h)`. -/
noncomputable def absVec (h : ℕ) (p : (Fin h → ℝ) × (Fin h → ℝ)) (i : Fin (2 * h)) : ℝ :=
  if hi : i.1 < h then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - h, by omega⟩

/-- Sign vector `+1` on `< h` and `-1` on `≥ h`, inside `Kˣ`. -/
noncomputable def sgnVec {K : Subfield ℝ} (h : ℕ) (i : Fin (2 * h)) : Kˣ :=
  if i.1 < h then 1 else -1

lemma sgnVec_coe {K : Subfield ℝ} (h : ℕ) (i : Fin (2 * h)) :
    (((sgnVec (K := K) h i : Kˣ) : K) : ℝ) = if i.1 < h then 1 else -1 := by
  dsimp [sgnVec]
  split_ifs <;> simp

lemma zVec_eq_sgn_mul_abs {K : Subfield ℝ} (h : ℕ) (p : (Fin h → ℝ) × (Fin h → ℝ))
    (i : Fin (2 * h)) :
    zVec h p i = (((sgnVec (K := K) h i : Kˣ) : K) : ℝ) * absVec h p i := by
  rw [sgnVec_coe]
  dsimp [zVec, absVec]
  split_ifs <;> ring

/-- Fiber bound for a single fixed valid partition `P` of `Fin (2 * h)`. -/
lemma partition_fiber_bound
    {h d : ℕ} (hh : 2 ≤ h) {C δ : ℚ} (hC : 0 < C) (hδ : 0 < δ)
    {ε₀ : ℚ} (hε₀_def : ε₀ = δ / (((2 * h - 1 : ℕ) : ℚ) * C))
    {M_C : ℝ} (hMC_ge1 : 1 ≤ M_C)
    (hblock_bound : ∀ (m : ℕ), 1 ≤ m → m < 2 * h →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin m → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin m → Kˣ),
            (unitSolSet Γ a).Finite ∧
            ((unitSolSet Γ a).ncard : ℝ) ≤
              M_C * Real.exp ((ε₀ : ℝ) * (multRank Γ : ℝ)))
    (K : Subfield ℝ) [NumberField K] (hdeg : Module.finrank ℚ K ≤ d)
    (A : Finset ℝ) (hN_ge2 : 2 ≤ A.card)
    (hA_mem_pos : ∀ x ∈ A, x ∈ K ∧ 0 < x)
    (hrank : (multRank (generatedRealSubgroup K A) : ℝ) ≤ (C : ℝ) * Real.log (A.card : ℝ))
    (P : Finset (Finset (Fin (2 * h))))
    (hPdisj : (P : Set (Finset (Fin (2 * h)))).PairwiseDisjoint id)
    (hPunion : P.biUnion id = Finset.univ)
    (hPge2 : ∀ B ∈ P, 2 ≤ B.card)
    (hPpos : 1 ≤ P.card) (hPle : P.card ≤ h - 1)
    [DecidablePred (fun p => IsMinVanishingPartition Finset.univ (zVec h p) P)] :
    (((nontrivialAdditiveEnergySet h A).filter
        (fun p => IsMinVanishingPartition Finset.univ (zVec h p) P)).card : ℝ) ≤
      M_C ^ (h - 1) * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ)) := by
  classical
  have hN_pos : (0 : ℝ) < (A.card : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
  let fibP := (nontrivialAdditiveEnergySet h A).filter
    (fun p => IsMinVanishingPartition Finset.univ (zVec h p) P)
  let liftK : ∀ x ∈ A, Kˣ := fun x hx =>
    Units.mk0 ⟨x, (hA_mem_pos x hx).1⟩ (by
      intro h0
      have : x = 0 := congrArg Subtype.val h0
      linarith [(hA_mem_pos x hx).2])
  have hliftK_mem : ∀ x (hx : x ∈ A), liftK x hx ∈ generatedRealSubgroup K A := fun x hx =>
    Subgroup.subset_closure (by simpa [liftK] using hx)
  -- Block reference indices and sizes
  let i0 : {B // B ∈ P} → Fin (2 * h) := fun B =>
    B.1.min' (Finset.card_pos.mp (by have := hPge2 B.1 B.2; omega))
  let B0 : {B // B ∈ P} → Finset (Fin (2 * h)) := fun B => B.1.erase (i0 B)
  let mB : {B // B ∈ P} → ℕ := fun B => (B0 B).card
  have hmB_eq : ∀ B : {B // B ∈ P}, mB B = B.1.card - 1 := fun B =>
    Finset.card_erase_of_mem (Finset.min'_mem _ _)
  have hmB_ge1 : ∀ B : {B // B ∈ P}, 1 ≤ mB B := fun B => by
    rw [hmB_eq B]; have := hPge2 B.1 B.2; omega
  have hmB_lt : ∀ B : {B // B ∈ P}, mB B < 2 * h := fun B => by
    rw [hmB_eq B]
    have hle2h : B.1.card ≤ 2 * h :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have := hPge2 B.1 B.2
    omega
  let eqvB : ∀ B : {B // B ∈ P}, Fin (mB B) ≃ B0 B := fun B => (B0 B).equivFin.symm
  have hsum_mB : ∑ B : {B // B ∈ P}, mB B ≤ 2 * h - 1 := by
    have hsum_cards : ∑ B ∈ P, B.card = 2 * h := by
      have h1 := Finset.card_biUnion (s := P) (t := id) (fun B₁ h₁ B₂ h₂ hne => hPdisj h₁ h₂ hne)
      rw [hPunion, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hsum_m : ∑ B : {B // B ∈ P}, mB B = ∑ B ∈ P, (B.card - 1) := by
      rw [← Finset.sum_attach P (fun B => B.card - 1)]
      exact Finset.sum_congr rfl (fun B _ => hmB_eq B)
    have hadd : ∑ B ∈ P, (B.card - 1) + P.card = 2 * h := by
      have h1 : ∑ B ∈ P, (B.card - 1 + 1) = ∑ B ∈ P, B.card :=
        Finset.sum_congr rfl (fun B hB => Nat.sub_add_cancel (by have := hPge2 B hB; omega))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_cards] at h1
      exact h1
    omega
  -- Per-block solution Finsets
  let ΓA := generatedRealSubgroup K A
  have hΓA_fin : FiniteMultRank ΓA := finiteMultRank_generatedRealSubgroup K A
  let ΓB : ∀ B : {B // B ∈ P}, Subgroup (Fin (mB B) → Kˣ) :=
    fun B => Subgroup.pi Set.univ (fun _ => ΓA)
  let aB : ∀ B : {B // B ∈ P}, Fin (mB B) → Kˣ :=
    fun B j => -(sgnVec h (eqvB B j).1 * (sgnVec h (i0 B))⁻¹)
  have hsol_block : ∀ B : {B // B ∈ P},
      (unitSolSet (ΓB B) (aB B)).Finite ∧
      ((unitSolSet (ΓB B) (aB B)).ncard : ℝ) ≤
        M_C * Real.exp ((ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ))) := by
    intro B
    have hfin_pi : FiniteMultRank (ΓB B) := finiteMultRank_pi ΓA (mB B) hΓA_fin
    have hrank_pi : multRank (ΓB B) = mB B * multRank ΓA := multRank_pi_eq ΓA (mB B) hΓA_fin
    rcases hblock_bound (mB B) (hmB_ge1 B) (hmB_lt B) K hdeg (ΓB B) hfin_pi (aB B) with
      ⟨hfin, hcard⟩
    rw [hrank_pi, Nat.cast_mul] at hcard
    exact ⟨hfin, hcard⟩
  let SolB : ∀ B : {B // B ∈ P}, Finset (Fin (mB B) → Kˣ) := fun B => (hsol_block B).1.toFinset
  have hSolB_card : ∀ B : {B // B ∈ P},
      ((SolB B).card : ℝ) ≤ M_C * Real.exp ((ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ))) := by
    intro B
    have heq : (SolB B).card = (unitSolSet (ΓB B) (aB B)).ncard :=
      (Set.ncard_eq_toFinset_card _ (hsol_block B).1).symm
    rw [heq]
    exact (hsol_block B).2
  let Target := (Fintype.piFinset (fun _ : {B // B ∈ P} => A)) ×ˢ (Fintype.piFinset SolB)
  have habs_mem : ∀ p ∈ fibP, ∀ i : Fin (2 * h), absVec h p i ∈ A := by
    intro p hp i
    rcases Finset.mem_filter.mp hp with ⟨hnt, _⟩
    rcases Finset.mem_filter.mp hnt with ⟨hE, _⟩
    rcases Finset.mem_filter.mp hE with ⟨hprod, _⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
    dsimp [absVec]
    split_ifs with hi
    · exact Fintype.mem_piFinset.mp ha _
    · exact Fintype.mem_piFinset.mp hb _
  -- Injection Φ : fibP → Target
  let Φ : ((Fin h → ℝ) × (Fin h → ℝ)) →
      ({B // B ∈ P} → ℝ) × (∀ B : {B // B ∈ P}, Fin (mB B) → Kˣ) := fun p =>
    if hp : p ∈ fibP then
      (fun B => absVec h p (i0 B),
       fun B j => liftK (absVec h p (eqvB B j).1) (habs_mem p hp _) *
         (liftK (absVec h p (i0 B)) (habs_mem p hp _))⁻¹)
    else
      (fun _ => 0, fun _ _ => 1)
  have hΦ_maps : Set.MapsTo Φ (fibP : Set _) (Target : Set _) := by
    intro p hp
    have hp' : p ∈ fibP := hp
    simp only [Φ, hp', ↓reduceDIte, Target, Finset.mem_coe, Finset.mem_product,
      Fintype.mem_piFinset]
    refine ⟨fun B => habs_mem p hp' (i0 B), fun B => ?_⟩
    rw [Set.Finite.mem_toFinset]
    have hPpart := (Finset.mem_filter.mp hp').2
    rcases hPpart.2.2 B.1 B.2 with ⟨_, hBsum, hBmin⟩
    let xB : Fin (mB B) → Kˣ := fun j =>
      liftK (absVec h p (eqvB B j).1) (habs_mem p hp' _) *
        (liftK (absVec h p (i0 B)) (habs_mem p hp' _))⁻¹
    change xB ∈ unitSolSet (ΓB B) (aB B)
    have hterm : ∀ j : Fin (mB B),
        (((aB B j : K) * (xB j : K) : K) : ℝ) = -(zVec h p (eqvB B j).1) / (zVec h p (i0 B)) := by
      intro j
      have h1 : (((aB B j : Kˣ) : K) : ℝ) =
          -((((sgnVec (K := K) h (eqvB B j).1 : Kˣ) : K) : ℝ) *
            (((sgnVec (K := K) h (i0 B) : Kˣ) : K) : ℝ)⁻¹) := by
        simp only [aB, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
        push_cast
        rfl
      have h2 : (((xB j : Kˣ) : K) : ℝ) = absVec h p (eqvB B j).1 * (absVec h p (i0 B))⁻¹ := by
        simp only [xB, Units.val_mul, Units.val_inv_eq_inv_val, liftK]
        push_cast
        rfl
      rw [Subring.coe_mul, h1, h2, zVec_eq_sgn_mul_abs (K := K), zVec_eq_sgn_mul_abs (K := K)]
      have hsgn_ne : (((sgnVec (K := K) h (i0 B) : Kˣ) : K) : ℝ) ≠ 0 := by
        rw [sgnVec_coe]; split_ifs <;> norm_num
      have habs_ne : absVec h p (i0 B) ≠ 0 :=
        ne_of_gt (hA_mem_pos _ (habs_mem p hp' (i0 B))).2
      field_simp [hsgn_ne, habs_ne]
    have hz0_ne : zVec h p (i0 B) ≠ 0 := by
      rw [zVec_eq_sgn_mul_abs (K := K)]
      refine mul_ne_zero ?_ (ne_of_gt (hA_mem_pos _ (habs_mem p hp' (i0 B))).2)
      rw [sgnVec_coe]; split_ifs <;> norm_num
    refine ⟨fun j _ => ΓA.mul_mem (hliftK_mem _ (habs_mem p hp' _))
      (ΓA.inv_mem (hliftK_mem _ (habs_mem p hp' _))), ?_, ?_⟩
    · -- IsUnitSol
      unfold IsUnitSol
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one]
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
      have hsum_B0 : ∑ j : Fin (mB B), zVec h p (eqvB B j).1 = ∑ i ∈ B0 B, zVec h p i := by
        refine Finset.sum_bij (fun j _ => (eqvB B j).1) ?_ ?_ ?_ ?_
        · intro j _; exact (eqvB B j).2
        · intro j₁ _ j₂ _ h; exact (eqvB B).injective (Subtype.ext h)
        · intro i hi; exact ⟨(eqvB B).symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      rw [hsum_B0]
      have hi0_mem : i0 B ∈ B.1 := Finset.min'_mem B.1 _
      have hadd := Finset.add_sum_erase B.1 (zVec h p) hi0_mem
      have hB0_sum : ∑ i ∈ B0 B, zVec h p i = -zVec h p (i0 B) := by
        change ∑ i ∈ B.1.erase (i0 B), zVec h p i = -zVec h p (i0 B)
        linarith
      rw [hB0_sum, neg_neg, div_self hz0_ne]
    · -- IsNonDegenerate
      intro I hIne _ hIsum
      have hIsum_real : ∑ j ∈ I, ((((aB B j : K) * (xB j : K)) : K) : ℝ) = 0 := by
        have := congrArg Subtype.val hIsum
        simpa [AddSubmonoidClass.coe_finsetSum] using this
      simp_rw [hterm] at hIsum_real
      rw [← Finset.sum_div, Finset.sum_neg_distrib] at hIsum_real
      have hsum_zero : ∑ j ∈ I, zVec h p (eqvB B j).1 = 0 := by
        have h1 := (div_eq_zero_iff.mp hIsum_real).resolve_right hz0_ne
        linarith
      let J : Finset (Fin (2 * h)) := I.image (fun j => (eqvB B j).1)
      have hJ_sub : J ⊆ B.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_of_mem_erase (eqvB B j).2
      have hJ_neq : J ≠ B.1 := by
        intro heq
        have hi0J : i0 B ∈ J := by rw [heq]; exact Finset.min'_mem _ _
        rcases Finset.mem_image.mp hi0J with ⟨j, _, hj⟩
        exact (Finset.mem_erase.mp (eqvB B j).2).1 hj
      have hJ_sum : ∑ i ∈ J, zVec h p i = 0 := by
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => (eqvB B).injective (Subtype.ext h))]
        exact hsum_zero
      exact hBmin J hJ_sub (hIne.image _) hJ_neq hJ_sum
  have hΦ_inj : Set.InjOn Φ (fibP : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ fibP := hp₁
    have hp₂' : p₂ ∈ fibP := hp₂
    simp only [Φ, hp₁', hp₂', ↓reduceDIte, Prod.mk.injEq] at heq
    rcases heq with ⟨href_eq, hrat_eq⟩
    have habs_eq : ∀ i : Fin (2 * h), absVec h p₁ i = absVec h p₂ i := by
      intro i
      have hi_mem : i ∈ P.biUnion id := by rw [hPunion]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hi_mem with ⟨B, hBP, hiB⟩
      let Bs : {B // B ∈ P} := ⟨B, hBP⟩
      by_cases hi0 : i = i0 Bs
      · rw [hi0]; exact congrFun href_eq Bs
      · have hiB0 : i ∈ B0 Bs := Finset.mem_erase.mpr ⟨hi0, hiB⟩
        let j : Fin (mB Bs) := (eqvB Bs).symm ⟨i, hiB0⟩
        have hj_val : (eqvB Bs j).1 = i := by simp [j]
        have hrat_j := congrFun (congrFun hrat_eq Bs) j
        have hrat_real : absVec h p₁ (eqvB Bs j).1 * (absVec h p₁ (i0 Bs))⁻¹ =
            absVec h p₂ (eqvB Bs j).1 * (absVec h p₂ (i0 Bs))⁻¹ := by
          have := congrArg (fun u : Kˣ => ((u : K) : ℝ)) hrat_j
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, liftK] at this
          push_cast at this
          exact this
        rw [hj_val] at hrat_real
        have href_Bs : absVec h p₁ (i0 Bs) = absVec h p₂ (i0 Bs) := congrFun href_eq Bs
        have hne0 : absVec h p₂ (i0 Bs) ≠ 0 :=
          ne_of_gt (hA_mem_pos _ (habs_mem p₂ hp₂' (i0 Bs))).2
        rw [href_Bs] at hrat_real
        exact mul_right_cancel₀ (inv_ne_zero hne0) hrat_real
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have hi := habs_eq ⟨i.1, by omega⟩
      simpa [absVec, i.2] using hi
    · have hi := habs_eq ⟨i.1 + h, by omega⟩
      have hnot : ¬ (i.1 + h < h) := by omega
      have hsub : i.1 + h - h = i.1 := by omega
      simpa [absVec, hnot, hsub] using hi
  -- Cardinality algebra
  have hcard_le : fibP.card ≤ Target.card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  have hTarget_card : (Target.card : ℝ) =
      (A.card : ℝ) ^ P.card * ∏ B : {B // B ∈ P}, ((SolB B).card : ℝ) := by
    simp only [Target, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  have hprod_bound : ∏ B : {B // B ∈ P}, ((SolB B).card : ℝ) ≤
      M_C ^ (h - 1) * (A.card : ℝ) ^ (δ : ℝ) := by
    have h1 : ∏ B : {B // B ∈ P}, ((SolB B).card : ℝ) ≤
        ∏ B : {B // B ∈ P},
          (M_C * Real.exp ((ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ)))) :=
      prod_le_prod_nonneg Finset.univ _ _ (fun B _ => Nat.cast_nonneg _) (fun B _ => hSolB_card B)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← Real.exp_sum] at h1
    have hMC_pow : M_C ^ P.card ≤ M_C ^ (h - 1) := pow_le_pow_right₀ hMC_ge1 hPle
    have h2h1_pos : (0 : ℝ) < ((2 * h - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * h - 1 by omega)
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hε₀_real : (ε₀ : ℝ) = (δ : ℝ) / (((2 * h - 1 : ℕ) : ℝ) * (C : ℝ)) := by
      rw [hε₀_def]; push_cast; rfl
    have hε₀_pos : (0 : ℝ) < (ε₀ : ℝ) := by rw [hε₀_real]; positivity
    have hsum_eq : ∑ B : {B // B ∈ P}, (ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ)) =
        (ε₀ : ℝ) * ((∑ B : {B // B ∈ P}, mB B : ℕ) : ℝ) * (multRank ΓA : ℝ) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun B _ => by ring)
    have hsum_le_real : ((∑ B : {B // B ∈ P}, mB B : ℕ) : ℝ) ≤ ((2 * h - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum_mB
    have hexp_arg : ∑ B : {B // B ∈ P}, (ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ)) ≤
        (δ : ℝ) * Real.log (A.card : ℝ) := by
      rw [hsum_eq]
      calc (ε₀ : ℝ) * ((∑ B : {B // B ∈ P}, mB B : ℕ) : ℝ) * (multRank ΓA : ℝ)
          ≤ (ε₀ : ℝ) * ((2 * h - 1 : ℕ) : ℝ) * ((C : ℝ) * Real.log (A.card : ℝ)) := by
            have ha1 : (ε₀ : ℝ) * ((∑ B : {B // B ∈ P}, mB B : ℕ) : ℝ) ≤
                (ε₀ : ℝ) * ((2 * h - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le_real (le_of_lt hε₀_pos)
            exact mul_le_mul ha1 hrank (Nat.cast_nonneg _) (by positivity)
        _ = (δ : ℝ) * Real.log (A.card : ℝ) := by
            rw [hε₀_real]
            field_simp [ne_of_gt h2h1_pos, ne_of_gt hC_pos]
    have hexp_le : Real.exp (∑ B : {B // B ∈ P}, (ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ))) ≤
        (A.card : ℝ) ^ (δ : ℝ) := by
      calc Real.exp (∑ B : {B // B ∈ P}, (ε₀ : ℝ) * ((mB B : ℝ) * (multRank ΓA : ℝ)))
          ≤ Real.exp ((δ : ℝ) * Real.log (A.card : ℝ)) := Real.exp_le_exp.mpr hexp_arg
        _ = (A.card : ℝ) ^ (δ : ℝ) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    exact h1.trans (mul_le_mul hMC_pow hexp_le (le_of_lt (Real.exp_pos _)) (by positivity))
  have hN_pow : (A.card : ℝ) ^ P.card ≤ (A.card : ℝ) ^ (h - 1) := pow_le_pow_right₀ hN_ge1 hPle
  have hrpow_combine : (A.card : ℝ) ^ (h - 1) * (A.card : ℝ) ^ (δ : ℝ) =
      (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ)) := by
    rw [← Real.rpow_natCast (A.card : ℝ) (h - 1), ← Real.rpow_add hN_pos]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  calc (fibP.card : ℝ)
      ≤ (Target.card : ℝ) := by exact_mod_cast hcard_le
    _ = (A.card : ℝ) ^ P.card * ∏ B : {B // B ∈ P}, ((SolB B).card : ℝ) := hTarget_card
    _ ≤ (A.card : ℝ) ^ (h - 1) * (M_C ^ (h - 1) * (A.card : ℝ) ^ (δ : ℝ)) :=
        mul_le_mul hN_pow hprod_bound (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
          (by positivity)
    _ = M_C ^ (h - 1) * ((A.card : ℝ) ^ (h - 1) * (A.card : ℝ) ^ (δ : ℝ)) := by ring
    _ = M_C ^ (h - 1) * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ)) := by rw [hrpow_combine]

end SumsetsAux

/-- **Theorem 1.4 (`thm:sumsets`):** Quantitative bounds for near-maximal iterated sumsets in
logarithmic multiplicative rank, proved directly from Theorem 1.1 (`UnitEquationBound`) with
zero extra hypotheses (algorithmic Turing-effectivity is outside scope). -/
theorem theorem_1_4_iterated_sumsets_proved
    (hMT1 : ∀ m, 1 ≤ m → UnitEquationBound m)
    (h : ℕ) (hh : 2 ≤ h) (d : ℕ) (hd : 1 ≤ d)
    (C : ℚ) (hC : 0 < C) (δ : ℚ) (hδ : 0 < δ) :
    ∃ C_sum : ℝ, 0 < C_sum ∧
      ∀ (K : Subfield ℝ) [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (A : Finset ℝ), 1 ≤ A.card →
          (∀ x ∈ A, x ∈ K ∧ 0 < x) →
          (multRank (generatedRealSubgroup K A) : ℝ) ≤ (C : ℝ) * Real.log (A.card : ℝ) →
          ((nontrivialAdditiveEnergy h A : ℝ) ≤
            C_sum * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ))) ∧
          ((additiveEnergy h A : ℝ) ≤
            (Nat.factorial h : ℝ) * (A.card : ℝ) ^ h +
              C_sum * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ))) ∧
          ((Nat.choose (A.card + h - 1) h : ℝ) -
              (1 / 2 : ℝ) * C_sum * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ)) ≤
            ((iteratedSumset h A).card : ℝ)) := by
  classical
  let ε₀ : ℚ := δ / (((2 * h - 1 : ℕ) : ℚ) * C)
  have h2h1_pos : (0 : ℚ) < ((2 * h - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < 2 * h - 1 by omega)
  have hε₀_pos : 0 < ε₀ := div_pos hδ (mul_pos h2h1_pos hC)
  have hC_exist : ∀ m : Fin (2 * h), ∃ Cm : ℝ, 1 ≤ Cm ∧
      (1 ≤ m.1 →
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d →
          ∀ (Γ : Subgroup (Fin m.1 → Kˣ)), FiniteMultRank Γ →
            ∀ (a : Fin m.1 → Kˣ),
              (unitSolSet Γ a).Finite ∧
              ((unitSolSet Γ a).ncard : ℝ) ≤
                Cm * Real.exp ((ε₀ : ℝ) * (multRank Γ : ℝ))) := by
    intro m
    by_cases hm : 1 ≤ m.1
    · rcases hMT1 m.1 hm d hd ε₀ hε₀_pos with ⟨Cm, hCm1, hCm_bound⟩
      exact ⟨Cm, hCm1, fun _ => hCm_bound⟩
    · exact ⟨1, le_rfl, fun h' => absurd h' hm⟩
  choose Ceq hCeq1 hCeq_bound using hC_exist
  let M_C : ℝ := Finset.univ.sup' ⟨⟨1, by omega⟩, Finset.mem_univ _⟩ Ceq
  have hMC_ge1 : 1 ≤ M_C :=
    (hCeq1 ⟨1, by omega⟩).trans (Finset.le_sup' Ceq (Finset.mem_univ ⟨1, by omega⟩))
  have hblock_bound : ∀ (m : ℕ), 1 ≤ m → m < 2 * h →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin m → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin m → Kˣ),
            (unitSolSet Γ a).Finite ∧
            ((unitSolSet Γ a).ncard : ℝ) ≤
              M_C * Real.exp ((ε₀ : ℝ) * (multRank Γ : ℝ)) := by
    intro m hm1 hmlt K _ _ hKd Γ hΓ a
    rcases hCeq_bound ⟨m, hmlt⟩ hm1 K hKd Γ hΓ a with ⟨hfin, hcard⟩
    refine ⟨hfin, hcard.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' Ceq (Finset.mem_univ ⟨m, hmlt⟩)) (le_of_lt (Real.exp_pos _)))⟩
  let ValidParts : Finset (Finset (Finset (Fin (2 * h)))) :=
    Finset.univ.filter (fun P =>
      (P : Set (Finset (Fin (2 * h)))).PairwiseDisjoint id ∧
      P.biUnion id = Finset.univ ∧
      (∀ B ∈ P, 2 ≤ B.card) ∧
      1 ≤ P.card ∧ P.card ≤ h - 1)
  let C_sum : ℝ := (max 1 ValidParts.card : ℝ) * M_C ^ (h - 1)
  have hCsum_pos : 0 < C_sum := by
    have h1 : (1 : ℝ) ≤ (max 1 ValidParts.card : ℝ) := by
      exact_mod_cast le_max_left 1 ValidParts.card
    have h2 : (1 : ℝ) ≤ M_C ^ (h - 1) := one_le_pow₀ hMC_ge1
    positivity
  refine ⟨C_sum, hCsum_pos, ?_⟩
  intro K _ hdeg A hAcard hA_mem_pos hrank
  suffices hnt_bound :
      (nontrivialAdditiveEnergy h A : ℝ) ≤
        C_sum * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ)) by
    refine ⟨hnt_bound, ?_, ?_⟩
    · have htot := SumsetsAux.additiveEnergy_le_trivial_add_nontrivial h A
      have htot_real : (additiveEnergy h A : ℝ) ≤
          (Nat.factorial h : ℝ) * (A.card : ℝ) ^ h + (nontrivialAdditiveEnergy h A : ℝ) := by
        exact_mod_cast htot
      linarith
    · have hsum_lb := SumsetsAux.iteratedSumset_card_lower_bound h A hAcard
      linarith
  by_cases hN1 : A.card = 1
  · have hnt0 : nontrivialAdditiveEnergy h A = 0 := by
      rcases Finset.card_eq_one.mp hN1 with ⟨x₀, rfl⟩
      unfold nontrivialAdditiveEnergy nontrivialAdditiveEnergySet
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hE, hneq⟩
      rcases Finset.mem_filter.mp hE with ⟨hprod, _⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      have ha_eq : p.1 = fun _ => x₀ := by
        ext i; exact Finset.mem_singleton.mp (Fintype.mem_piFinset.mp ha i)
      have hb_eq : p.2 = fun _ => x₀ := by
        ext i; exact Finset.mem_singleton.mp (Fintype.mem_piFinset.mp hb i)
      exact hneq (by rw [ha_eq, hb_eq])
    rw [hnt0, Nat.cast_zero]
    positivity
  · have hN_ge2 : 2 ≤ A.card := by omega
    let fibP := fun P => (nontrivialAdditiveEnergySet h A).filter
      (fun p => SumsetsAux.IsMinVanishingPartition Finset.univ (SumsetsAux.zVec h p) P)
    have hsub_union : nontrivialAdditiveEnergySet h A ⊆ ValidParts.biUnion fibP := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hE, hnt⟩
      rcases Finset.mem_filter.mp hE with ⟨hprod, hsum_ab⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      have ha_pos : ∀ i, 0 < p.1 i := fun i => (hA_mem_pos _ (Fintype.mem_piFinset.mp ha i)).2
      have hb_pos : ∀ i, 0 < p.2 i := fun i => (hA_mem_pos _ (Fintype.mem_piFinset.mp hb i)).2
      have hz_nz : ∀ i ∈ (Finset.univ : Finset (Fin (2 * h))), SumsetsAux.zVec h p i ≠ 0 := by
        intro i _; dsimp [SumsetsAux.zVec]
        split_ifs with hi
        · exact ne_of_gt (ha_pos _)
        · exact neg_ne_zero.mpr (ne_of_gt (hb_pos _))
      have hz_sum : ∑ i : Fin (2 * h), SumsetsAux.zVec h p i = 0 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (Fin (2 * h))))
          (p := fun i : Fin (2 * h) => i.1 < h) (f := SumsetsAux.zVec h p)
        have hleft : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h),
            SumsetsAux.zVec h p i = ∑ j : Fin h, p.1 j := by
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
          · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], rfl⟩
          · intro i hi
            have hlt : i.1 < h := (Finset.mem_filter.mp hi).2
            simp [SumsetsAux.zVec, hlt]
        have hright : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h),
            SumsetsAux.zVec h p i = - ∑ j : Fin h, p.2 j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun i hi => ⟨i.1 - h, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ h₁ i₂ h₂ h12
            have hn1 : ¬ i₁.1 < h := (Finset.mem_filter.mp h₁).2
            have hn2 : ¬ i₂.1 < h := (Finset.mem_filter.mp h₂).2
            have hv := congrArg Fin.val h12
            dsimp at hv
            exact Fin.ext (by omega)
          · intro j _
            refine ⟨⟨j.1 + h, by omega⟩, by simp, ?_⟩
            apply Fin.ext; dsimp; omega
          · intro i hi
            have hnl : ¬ i.1 < h := (Finset.mem_filter.mp hi).2
            simp [SumsetsAux.zVec, hnl]
        rw [hleft, hright] at hsplit
        linarith
      rcases SumsetsAux.exists_minVanishingPartition (SumsetsAux.zVec h p) (2 * h) Finset.univ
        (by simp) hz_nz hz_sum with ⟨P, hP⟩
      rcases SumsetsAux.partition_block_count_le hh ha_pos hb_pos hnt P hP with ⟨hge2, hpos, hle⟩
      exact Finset.mem_biUnion.mpr ⟨P,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.1, hP.2.1, hge2, hpos, hle⟩,
        Finset.mem_filter.mpr ⟨hp, hP⟩⟩
    have hcard_sum : (nontrivialAdditiveEnergy h A : ℝ) ≤
        ∑ P ∈ ValidParts, ((fibP P).card : ℝ) := by
      have hnat : nontrivialAdditiveEnergy h A ≤ ∑ P ∈ ValidParts, (fibP P).card :=
        (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hmax_ge : (ValidParts.card : ℝ) ≤ (max 1 ValidParts.card : ℝ) := by
      exact_mod_cast le_max_right 1 ValidParts.card
    calc (nontrivialAdditiveEnergy h A : ℝ)
        ≤ ∑ P ∈ ValidParts, ((fibP P).card : ℝ) := hcard_sum
      _ ≤ ∑ _P ∈ ValidParts, (M_C ^ (h - 1) * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ))) :=
          Finset.sum_le_sum (fun P hP => by
            rcases Finset.mem_filter.mp hP with ⟨_, hPdisj, hPunion, hPge2, hPpos, hPle⟩
            exact SumsetsAux.partition_fiber_bound hh hC hδ rfl hMC_ge1 hblock_bound
              K hdeg A hN_ge2 hA_mem_pos hrank P hPdisj hPunion hPge2 hPpos hPle)
      _ = (ValidParts.card : ℝ) * (M_C ^ (h - 1) * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (max 1 ValidParts.card : ℝ) *
            (M_C ^ (h - 1) * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hmax_ge (by positivity)
      _ = C_sum * (A.card : ℝ) ^ ((h : ℝ) - 1 + (δ : ℝ)) := by
          dsimp [C_sum]; ring

end ToricUnitEquations
