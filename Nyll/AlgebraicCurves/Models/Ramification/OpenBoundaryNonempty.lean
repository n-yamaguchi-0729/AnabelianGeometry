/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.JacobsonSpace

/-!
# Nonempty geometric boundary and actual omitted places

A nonempty closed complement of an open in a curve model contains an actual
closed point. The existing place equivalence turns that point into an
omitted place. This works over the original field in every characteristic.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.smooth

/-- The original open boundary contains a place exactly when the actual
complement of the open immersion contains a scheme point. -/
theorem openBoundaryPlaces_nonempty_iff_complement_nonempty
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme.{u}}
    (j : X ⟶ M.C) [IsOpenImmersion j] :
    (M.openBoundaryPlaces j).Nonempty ↔ ((Set.range j)ᶜ).Nonempty := by
  have : JacobsonSpace M.C := LocallyOfFiniteType.jacobsonSpace M.toBase
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(M.placeEquiv.symm v).val, hv⟩
  · intro h
    have hclosed : IsClosed ((Set.range j)ᶜ) :=
      j.isOpenEmbedding.isOpen_range.isClosed_compl
    obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints h hclosed.isLocallyClosed
    let xc : closedPoints M.C := ⟨x, hxc⟩
    refine ⟨M.placeEquiv xc, ?_⟩
    change (M.placeEquiv.symm (M.placeEquiv xc)).val ∉ Set.range j
    rw [M.placeEquiv.symm_apply_apply]
    exact hx


/-- A closed subscheme with the actual open complement has as many scheme
points as the omitted places. No splitting of the boundary is chosen. -/
theorem natCard_openBoundaryPlaces_eq_of_closed_complement
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) {X D : Scheme.{u}} [Nonempty X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (d : D ⟶ M.C) [IsClosedImmersion d]
    (hd : Set.range d = (Set.range j)ᶜ) :
    Nat.card (M.openBoundaryPlaces j) = Nat.card D := by
  classical
  have hgeneric : genericPoint M.C ∈ Set.range j :=
    ((genericPoint_spec M.C).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
      (by
        obtain ⟨z⟩ := (inferInstance : Nonempty X)
        exact ⟨j z, Set.mem_univ _, Set.mem_range_self z⟩)
  have hn (z : D) : d z ∉ Set.range j := by
    change d z ∈ (Set.range j)ᶜ
    rw [← hd]
    exact Set.mem_range_self z
  have hc (z : D) : d z ∈ closedPoints M.C :=
    mem_closedPoints_iff.mpr (isClosed_singleton_of_ne_genericPoint M.toBase (d z)
      (fun h => hn z (h.symm ▸ hgeneric)))
  let f : D → M.openBoundaryPlaces j := fun z =>
    ⟨M.placeEquiv ⟨d z, hc z⟩, by
      change (M.placeEquiv.symm (M.placeEquiv ⟨d z, hc z⟩)).val ∉ Set.range j
      rw [M.placeEquiv.symm_apply_apply]
      exact hn z⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact d.injective (congrArg Subtype.val (M.placeEquiv.injective
        (congrArg Subtype.val h)))
    · intro v
      obtain ⟨z, hz⟩ : ∃ z, d z = (M.placeEquiv.symm v.val).val := by
        change (M.placeEquiv.symm v.val).val ∈ Set.range d
        rw [hd]
        exact v.property
      refine ⟨z, Subtype.ext ?_⟩
      apply M.placeEquiv.symm.injective
      change M.placeEquiv.symm (M.placeEquiv ⟨d z, hc z⟩) = M.placeEquiv.symm v.val
      rw [M.placeEquiv.symm_apply_apply]
      exact Subtype.ext hz
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end AlgebraicCurve.CurveModel
