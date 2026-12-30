/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Logic.Function.Basic

/-! # Descent of transfer squares through surjective coordinates -/

@[expose] public section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- The commuting square of four actual maps, with the four carriers fixed independently. -/
def nativeRayTransferSquare
    {SourceLower : Type*} {SourceUpper : Type*} {TargetLower : Type*} {TargetUpper : Type*}
    (sourceTransfer : SourceLower → SourceUpper) (targetTransfer : TargetLower → TargetUpper)
    (sourceEquiv : SourceLower → TargetLower) (targetEquiv : SourceUpper → TargetUpper) : Prop :=
  ∀ x, targetEquiv (sourceTransfer x) = targetTransfer (sourceEquiv x)

/-- A native transfer square descends along surjective source coordinates
when both projections and both horizontal maps commute with transfer. -/
theorem nativeRayTransferSquare_of_surjective
    {SourceLower : Type*} {SourceUpper : Type*}
    {TargetLower : Type*} {TargetUpper : Type*}
    {SourceRayLower : Type*} {SourceRayUpper : Type*}
    {TargetRayLower : Type*} {TargetRayUpper : Type*}
    (sourceLower : SourceLower → SourceRayLower)
    (sourceUpper : SourceUpper → SourceRayUpper)
    (targetLower : TargetLower → TargetRayLower)
    (targetUpper : TargetUpper → TargetRayUpper)
    (sourceTransfer : SourceLower → SourceUpper)
    (targetTransfer : TargetLower → TargetUpper)
    (lowerMap : SourceLower → TargetLower) (upperMap : SourceUpper → TargetUpper)
    (sourceRayTransfer : SourceRayLower → SourceRayUpper)
    (targetRayTransfer : TargetRayLower → TargetRayUpper)
    (lowerRayMap : SourceRayLower → TargetRayLower)
    (upperRayMap : SourceRayUpper → TargetRayUpper)
    (hSurjective : Function.Surjective sourceLower)
    (hSource : ∀ a, sourceUpper (sourceTransfer a) = sourceRayTransfer (sourceLower a))
    (hTarget : ∀ a, targetUpper (targetTransfer a) = targetRayTransfer (targetLower a))
    (hNative : ∀ a, upperMap (sourceTransfer a) = targetTransfer (lowerMap a))
    (hLower : ∀ a, lowerRayMap (sourceLower a) = targetLower (lowerMap a))
    (hUpper : ∀ a, upperRayMap (sourceUpper a) = targetUpper (upperMap a)) :
    nativeRayTransferSquare sourceRayTransfer targetRayTransfer lowerRayMap upperRayMap := by
  intro x
  obtain ⟨a, rfl⟩ := hSurjective x
  exact (congrArg upperRayMap (hSource a).symm).trans
    ((hUpper (sourceTransfer a)).trans ((congrArg targetUpper (hNative a)).trans
      ((hTarget (lowerMap a)).trans (congrArg targetRayTransfer (hLower a).symm))))

end AnabelianGeometry.FiniteField.ArithmeticSection
