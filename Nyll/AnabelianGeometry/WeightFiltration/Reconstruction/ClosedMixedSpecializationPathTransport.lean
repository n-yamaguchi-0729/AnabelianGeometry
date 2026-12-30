/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Group
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization

/-! # Changing the relative path in closed mixed specialization -/

public section

noncomputable section

open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

/-- Conjugating mixed specialization by a geometric element transports the
arithmetic lift by the same conjugation, retaining its arithmetic label. -/
theorem ClosedMixedFibreArithmeticLift.nonempty_of_conjugateSpecialization
    {G H U P : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    {sigma : Set ℕ} {π : P →ₜ* Γ} [CompactSpace π.ker]
    {q : H →ₜ* G} {g : H →ₜ* P}
    {sp sp' : MixedAbelianProSigma.Quotient (G := U) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma}
    {d : U ≃ₜ* U} {γ : Γ} (S : ClosedMixedFibreArithmeticLift sigma π q g sp d γ)
    (c : MixedAbelianProSigma.Quotient (G := G) sigma)
    (hc : ∀ z, sp' z = c * sp z * c⁻¹) :
    Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp' d γ) := by
  let E := (MixedAbelianProSigma.congr sigma S.geometricEquiv).trans
    (arithmeticGeometricKernelEquiv sigma π)
  let w : ArithmeticQuotient sigma π.ker := E c
  let b := w * S.lift * w⁻¹
  let p := arithmeticProjection sigma π
  have hw : p w = 1 := (E c).property
  refine ⟨⟨S.geometricEquiv, S.geometricEquiv_apply, b, ?_, ?_⟩⟩
  · change p (w * S.lift * w⁻¹) = γ
    have hLabel : p S.lift = γ := S.label
    rw [map_mul, map_mul, map_inv, hw, hLabel, one_mul, inv_one, mul_one]
  · intro _ z
    apply Subtype.ext
    change (E (sp' (MixedAbelianProSigma.congr sigma d z)) : ArithmeticQuotient sigma π.ker) =
      b * (E (sp' z) : ArithmeticQuotient sigma π.ker) * b⁻¹
    have hAction := congrArg Subtype.val (S.intertwines z)
    change (E (sp (MixedAbelianProSigma.congr sigma d z)) : ArithmeticQuotient sigma π.ker) =
      S.lift * (E (sp z) : ArithmeticQuotient sigma π.ker) * S.lift⁻¹ at hAction
    simp only [hc, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hAction]
    dsimp only [b, w]
    group

end AnabelianGeometry.WeightFiltration
