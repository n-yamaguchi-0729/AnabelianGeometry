/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary

/-! # The omitted places of a curve with an enumerated closed boundary -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.CurveModel

universe u v

/-- A family enumerating the genuine closed complement labels the actual
omitted places, with each label given by the place of its original point. -/
theorem exists_openBoundaryPlaces_equiv_of_closedPointFamily
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme.{u}} (j : X ⟶ M.C)
    {I : Type*} (p : I → closedPoints M.C)
    (hp : Function.Injective fun i ↦ (p i).val)
    (hRange : Set.range (fun i ↦ (p i).val) = (Set.range j)ᶜ) :
    ∃ e : I ≃ M.openBoundaryPlaces j, ∀ i, (e i).val = M.placeOfPoint (p i) := by
  let label (i : I) : M.openBoundaryPlaces j := ⟨M.placeEquiv (p i), by
    change (M.placeEquiv.symm (M.placeEquiv (p i))).val ∉ Set.range j
    rw [M.placeEquiv.symm_apply_apply]
    change (p i).val ∈ (Set.range j)ᶜ
    rw [← hRange]
    exact ⟨i, rfl⟩⟩
  have he : Function.Bijective label := by
    constructor
    · intro i k h
      exact hp (congrArg Subtype.val (M.placeEquiv.injective (congrArg Subtype.val h)))
    · intro v
      have hr : (M.placeEquiv.symm v.val).val ∈ Set.range (fun i ↦ (p i).val) := by
        rw [hRange]
        exact v.property
      obtain ⟨i, hi⟩ := hr
      refine ⟨i, Subtype.ext ?_⟩
      exact (congrArg M.placeEquiv (Subtype.ext hi)).trans (M.placeEquiv.apply_symm_apply _)
  exact ⟨Equiv.ofBijective label he, fun _ ↦ rfl⟩

end AlgebraicCurve.CurveModel
