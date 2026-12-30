/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierPointSums
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Sections of a proper curve from rational places -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.CurveModel

universe u v

/-- The reduced closed point of a rational place is a section over the original base field. -/
theorem exists_closedSection_of_isRational_placeOfPoint
    {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F] (M : CurveModel k F)
    (x : closedPoints M.C) (hx : (M.placeOfPoint x).IsRational) :
    ∃ σ : Spec (.of k) ⟶ M.C,
      IsClosedImmersion σ ∧ σ ≫ M.toBase = 𝟙 _ ∧ Set.range σ = {x.val} := by
  let I := Modulus.closedPointIdeal x.val x.prop
  let g := I.subschemeι ≫ M.toBase
  obtain ⟨hg, hrank⟩ := M.closedPointIdeal_finite_and_finrank x
  have : IsFinite g := hg
  have : Flat g := by
    have : Subsingleton ↥(Spec (CommRingCat.of k)) :=
      (inferInstance : Subsingleton (PrimeSpectrum k))
    have : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
    infer_instance
  have : LocallyOfFinitePresentation g := inferInstance
  have : IsIso g := (g.isIso_iff_finrank_eq).mpr (funext fun t =>
    (hrank t).trans (Place.deg_eq_one_of_isRational hx))
  let σ := inv g ≫ I.subschemeι
  refine ⟨σ, inferInstance, ?_, ?_⟩
  · change (inv g ≫ I.subschemeι) ≫ M.toBase = _
    rw [Category.assoc]
    exact IsIso.inv_hom_id g
  · ext y
    change y ∈ Set.range (I.subschemeι ∘ inv g) ↔ y ∈ {x.val}
    rw [Set.range_comp, (Scheme.Hom.surjective (inv g)).range_eq, Set.image_univ,
      I.range_subschemeι, Set.mem_singleton_iff]
    exact Modulus.mem_support_closedPointIdeal x.val y x.prop

end AlgebraicCurve.CurveModel
