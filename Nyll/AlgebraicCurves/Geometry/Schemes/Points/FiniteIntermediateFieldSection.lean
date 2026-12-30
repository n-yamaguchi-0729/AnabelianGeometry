/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Morphisms.FiniteExtensionPoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# An actual rational section in a finite subfield of the fixed closure

A closed-point residue field is embedded into the fixed algebraically closed
field over the current coefficient field. Its literal field range is used
as the finite extension, and its residue point gives the section.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra

namespace AlgebraicGeometry.Scheme

universe u

/-- A nonempty finite-type scheme acquires a rational section over a finite
intermediate field of the already fixed algebraically closed coefficient field. -/
theorem exists_finiteIntermediateField_section
    (E κ : Type u) [Field E] [Field κ] [Algebra E κ] [IsAlgClosed κ]
    {C : Scheme.{u}} [Nonempty C]
    (c : C ⟶ Spec (.of E)) [LocallyOfFiniteType c] :
    ∃ (F : IntermediateField E κ) (_ : FiniteDimensional E F)
      (p : Spec (.of F) ⟶ C),
      p ≫ c = specMap E F ∧
      Nonempty (SchemeHomOver (𝟙 (Spec (.of F))) (baseChange E c F)) := by
  obtain ⟨F, hF, p, -, hp⟩ := exists_point_finite_intermediateField E κ c
  refine ⟨F, hF, p, hp, ⟨?_⟩⟩
  exact ⟨pullback.lift p (𝟙 _) (by rw [Category.id_comp]; exact hp),
    pullback.lift_snd _ _ _⟩

end AlgebraicGeometry.Scheme
