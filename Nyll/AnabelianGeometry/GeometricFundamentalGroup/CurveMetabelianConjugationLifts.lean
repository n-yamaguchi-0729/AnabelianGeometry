/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugation

/-! # Two actual arithmetic lifts differ by original geometric conjugation -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

private theorem conjugations_same_label_of_kernel_equiv
    {A H Γ : Type*} [Group A] [Group H] [Group Γ]
    (q : A →* Γ) (e : H ≃* q.ker) (γ δ : A) (hlabel : q δ = q γ)
    (fγ fδ : H → H)
    (hγ : ∀ z, (e (fγ z) : A) = γ * e z * γ⁻¹)
    (hδ : ∀ z, (e (fδ z) : A) = δ * e z * δ⁻¹) :
    ∃ h : H, ∀ z, h * fγ z * h⁻¹ = fδ z := by
  let d : q.ker := ⟨δ * γ⁻¹, by
    change q (δ * γ⁻¹) = 1
    rw [map_mul, map_inv, hlabel, mul_inv_cancel]⟩
  let h := e.symm d
  have heh : (e h : A) = δ * γ⁻¹ := congrArg Subtype.val (e.apply_symm_apply d)
  refine ⟨h, ?_⟩
  intro z
  apply e.injective
  apply Subtype.ext
  calc
    (e (h * fγ z * h⁻¹) : A) = (e h : A) * e (fγ z) * (e h)⁻¹ := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    _ = (δ * γ⁻¹) * (γ * (e z : A) * γ⁻¹) * (δ * γ⁻¹)⁻¹ := by
      simp only [Subgroup.coe_inv, heh, hγ]
    _ = δ * (e z : A) * δ⁻¹ := by group
    _ = e (fδ z) := (hδ z).symm

local instance compactCurveConjugationLiftsKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (p : ℕ) [Fact p.Prime]


/-- Equality of the original retained Galois labels produces the original
geometric inner conjugator between the two actual arithmetic actions. -/
theorem geometricProPMetabelianConjugation_same_label
    (γ δ : ArithmeticProPMetabelianQuotient p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f)))
    (hlabel : arithmeticProPMetabelianProjection p
        (arithmeticFundamentalGroupHom k κ f
          (xi ≫ Limits.pullback.snd (specMap k κ) f)) δ =
      arithmeticProPMetabelianProjection p
        (arithmeticFundamentalGroupHom k κ f
          (xi ≫ Limits.pullback.snd (specMap k κ) f)) γ) :
    ∃ h : MaxSolvQuot (Aut (fiber xi) ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2,
      ∀ z, h * geometricProPMetabelianConjugation k κ X f xi p γ z * h⁻¹ =
        geometricProPMetabelianConjugation k κ X f xi p δ z := by
  exact conjugations_same_label_of_kernel_equiv
    (arithmeticProPMetabelianProjection p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f))).toMonoidHom
    (geometricProPMetabelianKernelEquiv k κ X f xi p).toMulEquiv
    γ δ hlabel
    (geometricProPMetabelianConjugation k κ X f xi p γ)
    (geometricProPMetabelianConjugation k κ X f xi p δ)
    (geometricProPMetabelianConjugation_apply k κ X f xi p γ)
    (geometricProPMetabelianConjugation_apply k κ X f xi p δ)

end AnabelianGeometry.GeometricFundamentalGroup
