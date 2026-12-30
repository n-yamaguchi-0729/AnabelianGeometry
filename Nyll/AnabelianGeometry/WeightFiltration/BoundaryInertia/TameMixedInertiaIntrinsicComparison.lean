module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverSections

/-! # The marked first comparison on the original full abelian pro-Σ′ groups -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

/-- The intrinsic first geometric comparison is exactly the induced
comparison of the original full abelian pro-`sigma'` geometric groups. -/
theorem abelianFirstGeometricEquivOfMarked_arithmeticAbelianGeometricEquiv
    (sigma sigma' : Set ℕ)
    {P P' : Type u} [Group P] [Group P'] [TopologicalSpace P] [TopologicalSpace P']
    [IsTopologicalGroup P] [IsTopologicalGroup P'] [T2Space P] [T2Space P']
    [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
    (a : AbelianProSigmaQuotient sigma' π.toMonoidHom.ker) :
    abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he
        (arithmeticAbelianGeometricEquiv sigma sigma' π a) =
      arithmeticAbelianGeometricEquiv sigma sigma' π'
        (abelianGeometricEquivOfMarked sigma sigma' π π' e he a) := by
  let p := arithmeticProjection sigma sigma' π
  let p' := arithmeticProjection sigma sigma' π'
  let : CompactSpace p.toMonoidHom.ker := Function.Surjective.compactSpace
    (geometricKernelMap sigma sigma' π).continuous
    (geometricKernelMap_surjective sigma sigma' π)
  let : CompactSpace p'.toMonoidHom.ker := Function.Surjective.compactSpace
    (geometricKernelMap sigma sigma' π').continuous
    (geometricKernelMap_surjective sigma sigma' π')
  let K := kernelContinuousMulEquiv e p.toMonoidHom p'.toMonoidHom he
  let E := abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he
  let eB := arithmeticAbelianEquivOfMarked sigma sigma' π π' e he
  let s := abelianGeometricKernelEquiv sigma sigma' π
  let t := abelianGeometricKernelEquiv sigma sigma' π'
  let F := abelianGeometricEquivOfMarked sigma sigma' π π' e he
  have htarget : t (F a) = TopologicalAbelianization.congr K (s a) :=
    t.apply_symm_apply _
  have hgeo (b : TopologicalAbelianization p.toMonoidHom.ker) :
      E (arithmeticFirstGeometricEquiv p b) =
        arithmeticFirstGeometricEquiv p' (TopologicalAbelianization.congr K b) := by
    obtain ⟨d, rfl⟩ := TopologicalAbelianization.surjective_mk p.toMonoidHom.ker b
    apply Subtype.ext
    change eB (arithmeticAbelianFirstMk sigma sigma' π d.val) =
      arithmeticAbelianFirstMk sigma sigma' π' (e d.val)
    exact arithmeticAbelianEquivOfMarked_apply_firstMk sigma sigma' π π' e he d.val
  exact (hgeo (s a)).trans (congrArg (arithmeticFirstGeometricEquiv p') htarget.symm)

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
