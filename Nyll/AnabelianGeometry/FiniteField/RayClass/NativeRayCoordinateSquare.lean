/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Logic.Function.Basic

/-! # Descent from one system of absolute representatives -/

@[expose] public section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- A transfer square descends from the same absolute representatives on both sides. -/
theorem nativeRayCoordinateSquare_of_surjective
    {AbsoluteLower : Type*} {AbsoluteUpper : Type*}
    {SourceLower : Type*} {SourceUpper : Type*}
    {RayLower : Type*} {RayUpper : Type*}
    (lowerSource : AbsoluteLower → SourceLower) (upperSource : AbsoluteUpper → SourceUpper)
    (lowerQuotient : AbsoluteLower → RayLower) (upperQuotient : AbsoluteUpper → RayUpper)
    (absoluteTransfer : AbsoluteLower → AbsoluteUpper)
    (sourceTransfer : SourceLower → SourceUpper) (rayTransfer : RayLower → RayUpper)
    (lowerRay : SourceLower → RayLower) (upperRay : SourceUpper → RayUpper)
    (hSurjective : Function.Surjective lowerSource)
    (hSource : ∀ z, upperSource (absoluteTransfer z) = sourceTransfer (lowerSource z))
    (hQuotient : ∀ z, upperQuotient (absoluteTransfer z) = rayTransfer (lowerQuotient z))
    (hLower : ∀ z, lowerRay (lowerSource z) = lowerQuotient z)
    (hUpper : ∀ z, upperRay (upperSource z) = upperQuotient z)
    (a : SourceLower) : upperRay (sourceTransfer a) = rayTransfer (lowerRay a) := by
  obtain ⟨z, rfl⟩ := hSurjective a
  exact (congrArg upperRay (hSource z).symm).trans
    ((hUpper (absoluteTransfer z)).trans
      ((hQuotient z).trans (congrArg rayTransfer (hLower z).symm)))

end AnabelianGeometry.FiniteField.ArithmeticSection
