/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.DominantPreimmersionPullback
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FirstQuotientFunctoriality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackFundamentalGroup
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCoverImages

/-!
# Original three-step subgroups after restricting a proper cover

The actual pullback of a normal cover containing the geometric commutator
still contains the geometric commutator for the original open curve. Its
point is the original pullback-fibre transport, and the resulting open
normal subgroup belongs to that open curve's arithmetic three-step quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Dense open restriction preserves the actual cover and its original
pointed subgroup inside the arithmetic three-step quotient. The first-kernel
containment on the open curve is proved from its native compactification map. -/
theorem exists_threeStep_image_of_firstKernel_cover_restriction
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {U C : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [ConnectedSpace U]
    (j : U ⟶ C) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
    (c : C ⟶ Spec (.of k)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ U) (B : FiniteEtale C) [IsGalois B]
    (y : (fiber (xi ≫ j)).obj B)
    (hfirst : arithmeticFirstKernel
      (arithmeticFundamentalGroupHom k κ c (xi ≫ j)).toMonoidHom.ker ≤
        MulAction.stabilizer π₁ᵉᵗ(xi ≫ j) y) :
    let P := (pullback j).obj B
    IsGalois P ∧ ∃ yU : (fiber xi).obj P,
      MulAction.stabilizer π₁ᵉᵗ(xi) yU =
        (MulAction.stabilizer π₁ᵉᵗ(xi ≫ j) y).comap
          (fundamentalGroupHom j xi).toMonoidHom ∧
      ∃ H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
          (arithmeticFundamentalGroupHom k κ (j ≫ c) xi).toMonoidHom.ker),
        H.toSubgroup.comap (arithmeticThreeStepMk
          (arithmeticFundamentalGroupHom k κ (j ≫ c) xi).toMonoidHom.ker).toMonoidHom =
            MulAction.stabilizer π₁ᵉᵗ(xi) yU ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (arithmeticFundamentalGroupHom k κ (j ≫ c) xi)).toMonoidHom.ker ≤ H.toSubgroup := by
  intro P
  have hP : IsGalois P :=
    pullback_obj_isGalois_of_isPreimmersion_of_isDominant j B inferInstance
  let yU : (fiber xi).obj P :=
    transportedPointOfCompIso (pullback j) (pullbackFiberIso j xi) B y
  have hstab : MulAction.stabilizer π₁ᵉᵗ(xi) yU =
      (MulAction.stabilizer π₁ᵉᵗ(xi ≫ j) y).comap
        (fundamentalGroupHom j xi).toMonoidHom :=
    stabilizer_transportedPointOfCompIso (pullback j) (pullbackFiberIso j xi) B y
  let π := arithmeticFundamentalGroupHom k κ (j ≫ c) xi
  have hfirstU : arithmeticFirstKernel π.toMonoidHom.ker ≤
      MulAction.stabilizer π₁ᵉᵗ(xi) yU := by
    rw [hstab]
    exact (arithmeticFirstKernel_le_comap_fundamentalGroupHom k κ j c xi).trans
      (Subgroup.comap_mono hfirst)
  let N : OpenNormalSubgroup π₁ᵉᵗ(xi) :=
    { toOpenSubgroup := ⟨MulAction.stabilizer π₁ᵉᵗ(xi) yU,
        stabilizer_isOpen π₁ᵉᵗ(xi) yU⟩
      isNormal' := stabilizer_normal_of_isGalois (fiber xi) P yU }
  obtain ⟨H, hH, hHfirst⟩ := exists_threeStep_normalCover_image π N hfirstU
  exact ⟨hP, yU, hstab, H, hH, hHfirst⟩

end AlgebraicGeometry.FiniteEtale
