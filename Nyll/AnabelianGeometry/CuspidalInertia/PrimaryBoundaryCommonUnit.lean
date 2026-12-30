/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.EtaleFundamentalGroups.Inertia.PrimaryRootsPadicParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CommonPadicInertiaUnit

/-!
# One p-adic unit from the original full-roots boundary relations

The primary parameter and both reduced boundary relations are constructed from the original
full roots system and its original exact diagonal relations. Thus preservation of the actual
primary inertia ranges forces one common unit, without supplying the primary diagonal kernel
or a p-adic parameter isomorphism.
-/

@[expose] public section
noncomputable section

open ProCGroups ProCGroups.ProC EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

universe u v w

private theorem range_comp_surjective
    {A B C : Type*} [Group A] [Group B] [Group C]
    (f : B →* C) (e : A →* B) (he : Function.Surjective e) :
    (f.comp e).range = f.range := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := he b
    exact ⟨a, rfl⟩

/-- The actual primary reductions of two original full-roots boundary families
have one common p-adic unit whenever their inertia ranges correspond. -/
theorem exists_common_padic_unit_of_full_roots_boundary_relations
    (k E : Type u) [Field k] [Field E] [CharZero k] [CharZero E] [IsAlgClosed E]
    (p : ℕ) [Fact p.Prime]
    {ι : Type*} [Fintype ι] (i₀ : ι)
    {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {C : Type w} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [T2Space C] [TotallyDisconnectedSpace C]
    (b : ι → (primeToRootsSystem k E).inverseLimit →ₜ* B)
    (c : ι → (primeToRootsSystem k E).inverseLimit →ₜ* C)
    (hb : ∀ i, Function.Injective (b i)) (hc : ∀ i, Function.Injective (c i))
    (hsource : ∀ t : (primeToRootsSystem k E).inverseLimit, (∏ i, b i t) = 1)
    (htarget : ∀ t : ι → (primeToRootsSystem k E).inverseLimit,
      (∏ i, c i (t i)) = 1 → ∀ i j, t i = t j)
    (α : (B ⧸ proCResidualCore (FiniteGroupClass.pGroup p) B) ≃*
      (C ⧸ proCResidualCore (FiniteGroupClass.pGroup p) C))
    (hrange : ∀ i, (primaryQuotientMap p (b i)).toMonoidHom.range.map α.toMonoidHom =
      (primaryQuotientMap p (c i)).toMonoidHom.range) :
    ∃ e : Multiplicative ℤ_[p] ≃ₜ*
        ((primeToRootsSystem k E).inverseLimit ⧸ proCResidualCore (FiniteGroupClass.pGroup p)
          (primeToRootsSystem k E).inverseLimit),
      ∃ u : ℤ_[p]ˣ, ∀ (i : ι) (a : ℤ_[p]),
        α (primaryQuotientMap p (b i) (e (Multiplicative.ofAdd a))) =
          primaryQuotientMap p (c i) (e (Multiplicative.ofAdd ((u : ℤ_[p]) * a))) := by
  obtain ⟨e⟩ := exists_primaryRoots_padic_equiv k E p
  let b' := fun i => (primaryQuotientMap p (b i)).toMonoidHom.comp e.toMonoidHom
  let c' := fun i => (primaryQuotientMap p (c i)).toMonoidHom.comp e.toMonoidHom
  have hb' (i : ι) : Function.Injective (b' i) :=
    (primaryQuotientMap_injective p (b i) (hb i)).comp e.injective
  have hc' (i : ι) : Function.Injective (c' i) :=
    (primaryQuotientMap_injective p (c i) (hc i)).comp e.injective
  have hrange' (i : ι) : (b' i).range.map α.toMonoidHom = (c' i).range := by
    rw [range_comp_surjective _ _ e.surjective,
      range_comp_surjective _ _ e.surjective]
    exact hrange i
  have hsource' (a : Multiplicative ℤ_[p]) : (∏ i, b' i a) = 1 :=
    primaryQuotient_boundary_diagonal_relation p b hsource (e a)
  have htarget' (a : ι → Multiplicative ℤ_[p])
      (ha : (∏ i, c' i (a i)) = 1) : ∀ i j, a i = a j := by
    have h := primaryQuotient_boundary_relation_is_diagonal p c htarget
      (fun i => e (a i)) ha
    intro i j
    exact e.injective (h i j)
  obtain ⟨u, hu⟩ := exists_common_padic_unit_of_diagonal_relations
    b' c' hb' hc' α hrange' hsource' htarget' i₀
  exact ⟨e, u, hu⟩

end AnabelianGeometry.CuspidalInertia
