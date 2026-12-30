/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Nyll.SchemeTheory.Morphisms.GeometricDescent
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced

/-! # Descent of geometric integrality across a field extension -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Geometric integrality descends through a field extension. Reducedness
descends by Stacks Project, Tag 06QM, and irreducibility passes to a continuous
surjective image. -/
theorem GeometricallyIntegral.of_isPullback_of_geometricallyIntegral
    {κ k : Type u} [Field κ] [Field k] [Algebra κ k]
    {C C' : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of κ))
    (c' : C' ⟶ Spec (CommRingCat.of k)) (g : C' ⟶ C)
    (h : IsPullback g c' c (Spec.map (CommRingCat.ofHom (algebraMap κ k))))
    [GeometricallyIntegral c'] : GeometricallyIntegral c := by
  let : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) (IsIntegral ·) :=
    ⟨fun e he ↦
      have : IsIntegral _ := he
      IsIntegral.of_isIso e.hom⟩
  let : (geometrically (IsIntegral ·)).DescendsAlong
      (@Surjective : MorphismProperty Scheme.{u}) :=
    geometrically_descendsAlong_surjective _ (fun X Y p _ _ hp ↦ by
      have : IsIntegral X := hp
      have : IsReduced Y := AlgebraicGeometry.isReduced_of_flat_of_surjective p
      have : IrreducibleSpace Y := p.surjective.irreducibleSpace p.continuous
      exact isIntegral_of_irreducibleSpace_of_isReduced Y)
  have coverSurjective : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ k))) :=
    ⟨fun x ↦ ⟨default, Subsingleton.elim _ x⟩⟩
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong
    (P := geometrically (IsIntegral ·)) (Q := @Surjective) h.flip coverSurjective
    (GeometricallyIntegral.geometrically_isIntegral (f := c'))⟩

end AlgebraicGeometry
