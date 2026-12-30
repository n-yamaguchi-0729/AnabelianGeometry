/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedProperFibre
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameMixedCenter

/-! # Boundary cardinality of the very same closed tame specialization model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The canonical closed model used in specialization has exactly the
original split boundary. Both projection equalities identify its marked open. -/
theorem natCard_completedClosedBoundary_of_splitSections
    {R κ F : Type} [CommRing R] [Field κ] [Field F] [Algebra κ F]
    {C : Scheme} (c : C ⟶ Spec (.of R)) (s : Spec (.of κ) ⟶ Spec (.of R))
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    {T : Type} (m : T → (Spec (.of R) ⟶ C)) (hm : ∀ t, m t ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ t, Set.range (m t))
    (hDisj : ∀ t t', t ≠ t' → Disjoint (Set.range (m t)) (Set.range (m t')))
    (M : CurveModel κ F) (e : M.C ≅ pullback c s) :
    let Q := I.supportComplement
    let q := Q.ι ≫ c
    ∀ (j : pullback s q ⟶ M.C) [IsOpenImmersion j],
      e.hom ≫ pullback.snd c s = M.toBase →
      j ≫ e.hom ≫ pullback.fst c s = pullback.snd s q ≫ Q.ι →
      j ≫ M.toBase = pullback.fst s q →
      Nat.card (M.openBoundaryPlaces j) = Nat.card T := by
  intro Q q j hJ he hClosed hCoefficient
  let z := pullback.fst c s
  let a (t : T) := baseChangeBoundarySection c s (m t) (hm t)
  let n (t : T) := a t ≫ e.inv
  have hInj (x : Spec (.of R)) : Function.Injective (fun t => m t x) := by
    intro t u h
    by_contra hne
    exact Set.disjoint_left.mp (hDisj t u hne) (Set.mem_range_self x) ⟨x, h.symm⟩
  have hDisj' := disjoint_baseChangeBoundarySections c s m hm hInj
  have hN (t : T) : n t ≫ M.toBase = 𝟙 _ := by
    change (a t ≫ e.inv) ≫ M.toBase = _
    rw [Category.assoc, ← he, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp]
    exact baseChangeBoundarySection_snd c s (m t) (hm t)
  have hNInj : Function.Injective (fun t => n t (IsLocalRing.closedPoint κ)) := by
    intro t u htu
    by_contra hne
    let pt := IsLocalRing.closedPoint κ
    have h : a t pt = a u pt := e.inv.homeomorph.injective htu
    exact Set.disjoint_left.mp (hDisj' t u hne) (Set.mem_range_self pt) ⟨pt, h.symm⟩
  have hClosed' : (j ≫ e.hom) ≫ z = pullback.snd s q ≫ Q.ι := by
    simpa only [Category.assoc, z] using hClosed
  have hCoefficient' : (j ≫ e.hom) ≫ pullback.snd c s = pullback.fst s q := by
    rw [Category.assoc, he, hCoefficient]
  have hOpen := relativeFibreOpen_range_of_projections c Q.ι s (j ≫ e.hom) hClosed' hCoefficient'
  have hSupport : (Set.range (j ≫ e.hom))ᶜ = ⋃ t, Set.range (a t) := by
    rw [hOpen, Scheme.Opens.range_ι]
    change ((z ⁻¹ᵁ I.supportComplement : Set (pullback c s : Scheme))ᶜ) = _
    rw [← I.supportComplement_comap z]
    change ((I.comap z).support : Set (pullback c s : Scheme))ᶜᶜ = _
    rw [compl_compl]
    exact (splitBoundary_comap c s I m hm hI).2
  have hComplement : (Set.range j)ᶜ = ⋃ t, Set.range (n t) := by
    ext x
    have hJx : x ∈ Set.range j ↔ e.hom x ∈ Set.range (j ≫ e.hom) := by
      constructor
      · rintro ⟨w, rfl⟩
        exact Set.mem_range_self w
      · rintro ⟨w, hw⟩
        exact ⟨w, e.hom.homeomorph.injective hw⟩
    change x ∉ Set.range j ↔ x ∈ ⋃ t, Set.range (n t)
    rw [hJx]
    change e.hom x ∈ (Set.range (j ≫ e.hom))ᶜ ↔ _
    rw [hSupport]
    constructor
    · intro hx
      obtain ⟨t, w, hw⟩ := Set.mem_iUnion.mp hx
      have hx' : n t w = x := by
        change e.inv (a t w) = x
        rw [hw]
        exact congrArg (fun f : M.C ⟶ M.C => f x) e.hom_inv_id
      exact Set.mem_iUnion.mpr ⟨t, w, hx'⟩
    · intro hx
      obtain ⟨t, w, rfl⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨t, w, ?_⟩
      exact (congrArg (fun f : pullback c s ⟶ pullback c s => f (a t w)) e.inv_hom_id).symm
  exact natCard_openBoundaryPlaces_of_splitSections M j n hN hNInj hComplement

/-- Hyperbolicity implies the center condition for the closed mixed
geometric group, including for the empty marked divisor. -/
theorem completedClosedMixedCenter_of_hyperbolic
    {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F]
    (M : CurveModel κ F) {Z : Scheme} [IsIntegral Z] [IsNormalIntegral Z]
    [IsLocallyNoetherian Z] (j : Z ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (p : ℕ) [Fact p.Prime] [CharP κ p] (sigma : Set ℕ) (hp : p ∉ sigma)
    (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime)
    (hType : 2 < 2 * genusFF κ F + Nat.card (M.openBoundaryPlaces j))
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ Z) :
    Subgroup.center (MixedAbelianProSigma.Quotient (G := π₁ᵗ(M.toBase, j, y)) sigma) = ⊥ := by
  let : CompactSpace M.C := QuasiCompact.compactSpace_of_compactSpace M.toBase
  let : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace j
  have hC := Nat.card_eq_card_finite_toFinset (M.openBoundaryPlaces_finite j)
  have hHyper : 0 < 2 * (genusFF κ F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2 := by
    rw [← hC]
    omega
  obtain ⟨ℓ, hm, hℓ⟩ := hPrime
  have hne : ℓ ≠ p := fun h => hp (h ▸ hm)
  exact (AnabelianGeometry.tame_curve_mixedSigma_torsionFree_centerFree_charP M j p hHyper sigma
    ⟨ℓ, hℓ, hm, hne⟩ y).2

/-- Three original marks imply the center condition for the closed mixed
geometric group in the joint arithmetic comparison. -/
theorem completedClosedMixedCenter_of_boundaryCard
    {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F]
    (M : CurveModel κ F) {Z : Scheme} [IsIntegral Z] [IsNormalIntegral Z]
    [IsLocallyNoetherian Z] (j : Z ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (p : ℕ) [Fact p.Prime] [CharP κ p] (sigma : Set ℕ) (hp : p ∉ sigma)
    (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime) (hThree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ Z) :
    Subgroup.center (MixedAbelianProSigma.Quotient (G := π₁ᵗ(M.toBase, j, y)) sigma) = ⊥ := by
  exact completedClosedMixedCenter_of_hyperbolic M j p sigma hp hPrime (by omega) y

end AnabelianGeometry.WeightFiltration
