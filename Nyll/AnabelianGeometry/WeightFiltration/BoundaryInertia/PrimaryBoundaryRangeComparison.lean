/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaMap
public import Nyll.ProCGroups.Abelian.MaximalProPAbelianization
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundarySeparation

/-!
# Primary inertia ranges in the two abelian quotient models

The recognition theorem uses the abelianization of the geometric pro-p group. The boundary
separation theorem uses the primary quotient of the full geometric abelianization. The
canonical comparison identifies the two images of each actual boundary inertia group.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

local instance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]

local notation "Γ" => Aut (FiniteEtale.fiber
  (Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
    X.fromSpecStalk (genericPoint X)))

variable (p : ℕ) [Fact p.Prime]
    {P : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (π : Aut (FiniteEtale.fiber
      (Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
        X.fromSpecStalk (genericPoint X))) →ₜ* P)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)

omit [IsCurveOver K F] [CompactSpace X] [Algebra K Ω]
  [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω] in
/-- The canonical quotient comparison carries a primary boundary range to the
image of the same generic-place inertia group in the pro-p abelianization. -/
theorem map_primary_boundaryPlaceInertiaHom_range (v : M.openBoundaryPlaces j) :
    let b : (primeToRootsSystem K K).inverseLimit →ₜ* TopologicalAbelianization Γ :=
      boundaryPlaceInertiaHom M j hj hfield Q v
    let e : AbelianProPQuotient p Γ ≃ₜ* TopologicalAbelianization P :=
      maximalProPAbelianizationEquiv p π hπ
    (primaryQuotientMap p b).toMonoidHom.range.map e.toMonoidHom =
      (genericPlaceInertia X v.val (Q v)).map
        ((TopologicalAbelianization.mkₜ P).comp π).toMonoidHom := by
  intro b e
  have hb : b.toMonoidHom.range =
      (genericPlaceInertia X v.val (Q v)).map (TopologicalAbelianization.mk Γ) :=
    boundaryPlaceInertiaHom_range M j hj hfield Q v
  have hprimary : (primaryQuotientMap p b).toMonoidHom.range =
      b.toMonoidHom.range.map (QuotientGroup.mk' _) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ t
      refine ⟨b a, ⟨a, rfl⟩, ?_⟩
      exact (primaryQuotientMap_apply_mk p b a).symm
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨QuotientGroup.mk' _ a, primaryQuotientMap_apply_mk p b a⟩
  rw [hprimary, hb]
  simp only [Subgroup.map_map]
  apply congrArg (fun f => (genericPlaceInertia X v.val (Q v)).map f)
  apply MonoidHom.ext
  intro g
  exact maximalProPAbelianizationEquiv_apply_mk p π hπ g

include hj hfield Q p hπ in
/-- With at least three boundary places, their images in the actual pro-p
abelianization distinguish the places. -/
theorem genericPlaceInertia_proPAbelian_range_injective
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) :
    Function.Injective (fun v : M.openBoundaryPlaces j =>
      (genericPlaceInertia X v.val (Q v)).map
        ((TopologicalAbelianization.mkₜ P).comp π).toMonoidHom) := by
  intro v w h
  apply primary_boundaryPlaceInertiaHom_range_injective M j hj hfield Q p hthree
  apply Subgroup.map_injective (f := (maximalProPAbelianizationEquiv p π hπ).toMonoidHom)
    (maximalProPAbelianizationEquiv p π hπ).injective
  have hv := map_primary_boundaryPlaceInertiaHom_range M j hj hfield Q p π hπ v
  have hw := map_primary_boundaryPlaceInertiaHom_range M j hj hfield Q p π hπ w
  exact hv.trans (h.trans hw.symm)

end AnabelianGeometry.WeightFiltration
