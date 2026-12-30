/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.EtaleFundamentalGroups.Inertia.PrimaryRootsPadicParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryRangeSeparation

/-!
# Primary inertia ranges distinguish the original cusps

The canonical primary section carries an intersection of primary inertia images into the
original full inertia intersection. The existing geometric separation theorem therefore
applies before primary reduction. A nonzero p-adic parameter then distinguishes the actual
primary ranges.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

/-- Primary reduction preserves trivial intersection of two original
continuous abelian images. -/
theorem primaryQuotientMap_range_inf_eq_bot
    (p : ℕ) [Fact p.Prime]
    {A B : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (f g : A →ₜ* B) (hfg : f.toMonoidHom.range ⊓ g.toMonoidHom.range = ⊥) :
    (primaryQuotientMap p f).toMonoidHom.range ⊓
      (primaryQuotientMap p g).toMonoidHom.range = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hx.2
  have hs : primaryQuotientSection p B x ∈ f.toMonoidHom.range ⊓ g.toMonoidHom.range := by
    exact ⟨⟨primaryQuotientSection p A a,
      (primaryQuotientSection_naturality p f a).trans
        (congrArg (primaryQuotientSection p B) ha)⟩,
      ⟨primaryQuotientSection p A b,
      (primaryQuotientSection_naturality p g b).trans
        (congrArg (primaryQuotientSection p B) hb)⟩⟩
  change x = 1
  apply primaryQuotientSection_injective p B
  rw [map_one]
  exact Subgroup.mem_bot.mp (hfg ▸ hs)

end ProCGroups.ProC

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

local instance primaryBoundaryAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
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

include hj hfield in
/-- The primary abelian inertia ranges distinguish every actual cusp as soon
as the original boundary has at least three points. -/
theorem primary_boundaryPlaceInertiaHom_range_injective
    (p : ℕ) [Fact p.Prime] (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) :
    Function.Injective (fun v : M.openBoundaryPlaces j =>
      (primaryQuotientMap p (boundaryPlaceInertiaHom M j hj hfield Q v)).toMonoidHom.range) := by
  classical
  let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
  intro v w hvw
  by_contra hne
  have hthree' : 3 ≤ Fintype.card (M.openBoundaryPlaces j) := by
    simpa only [Nat.card_eq_fintype_card] using hthree
  have hlt : ({v, w} : Finset (M.openBoundaryPlaces j)).card <
      (Finset.univ : Finset (M.openBoundaryPlaces j)).card := by
    have hcard := Finset.card_le_two (a := v) (b := w)
    simp only [Finset.card_univ]
    omega
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hrne : r ≠ v ∧ r ≠ w := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hr
  let f := boundaryPlaceInertiaHom M j hj hfield Q v
  let g := boundaryPlaceInertiaHom M j hj hfield Q w
  have hfg : (primaryQuotientMap p f).toMonoidHom.range =
      (primaryQuotientMap p g).toMonoidHom.range := hvw
  have hsep : (primaryQuotientMap p f).toMonoidHom.range ⊓
      (primaryQuotientMap p g).toMonoidHom.range = ⊥ :=
    primaryQuotientMap_range_inf_eq_bot p f g
      (boundaryPlaceInertiaHom_range_inf_eq_bot M j hj hfield Q
        v w r hne hrne.1.symm hrne.2.symm)
  obtain ⟨e⟩ := exists_primaryRoots_padic_equiv K K p
  let t := e (Multiplicative.ofAdd (1 : ℤ_[p]))
  have ht : t ≠ 1 := by
    intro h
    have hh := e.injective (h.trans (map_one e).symm)
    exact (one_ne_zero : (1 : ℤ_[p]) ≠ 0) (congrArg Multiplicative.toAdd hh)
  have hm : primaryQuotientMap p f t ∈
      (primaryQuotientMap p f).toMonoidHom.range ⊓
        (primaryQuotientMap p g).toMonoidHom.range := by
    refine ⟨⟨t, rfl⟩, ?_⟩
    exact hfg ▸ (show primaryQuotientMap p f t ∈
      (primaryQuotientMap p f).toMonoidHom.range from ⟨t, rfl⟩)
  have hzero : primaryQuotientMap p f t = 1 := Subgroup.mem_bot.mp (hsep ▸ hm)
  apply ht
  exact primaryQuotientMap_injective p f
    (boundaryPlaceInertiaHom_injective_of_ne M j hj hfield Q v w hne)
      (hzero.trans (map_one (primaryQuotientMap p f)).symm)

end AnabelianGeometry.WeightFiltration
