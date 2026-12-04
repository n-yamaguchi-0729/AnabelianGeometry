/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.GeometricProPAbelianGaloisAction
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-! # Marked arithmetic equivalences preserve the geometric pro-p abelian action

Actual arithmetic lifts with the same marked label act by conjugation.
The restriction to their original geometric kernels commutes with that
conjugation, so the induced abelian equivalence is Galois equivariant.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactMarkedAbelianGaloisKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X₁ X₂ : Scheme) [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f₁ : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) f₂ : Scheme)]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    (xi₁ : Spec (.of Ω₁) ⟶ Limits.pullback (specMap k κ) f₁)
    (xi₂ : Spec (.of Ω₂) ⟶ Limits.pullback (specMap k κ) f₂)
    (p : ℕ) [Fact p.Prime]

/-- An original marked arithmetic pro-p metabelian map induces a map of the
actual geometric pro-p abelianizations commuting with each Galois element. -/
theorem markedProPMetabelianInducedAbelianEquiv_galois
    (σ : κ ≃ₐ[k] κ) :
    let q₁ := arithmeticFundamentalGroupHom k κ f₁
      (xi₁ ≫ Limits.pullback.snd (specMap k κ) f₁)
    let q₂ := arithmeticFundamentalGroupHom k κ f₂
      (xi₂ ≫ Limits.pullback.snd (specMap k κ) f₂)
    let r₁ := arithmeticProPMetabelianProjection p q₁
    let r₂ := arithmeticProPMetabelianProjection p q₂
    ∀ (Φ : ArithmeticProPMetabelianQuotient p q₁ ≃ₜ* ArithmeticProPMetabelianQuotient p q₂)
      (hΦ : ∀ γ, r₂ (Φ γ) = r₁ γ),
      let E₁ := geometricProPMetabelianKernelEquiv k κ X₁ f₁ xi₁ p
      let E₂ := geometricProPMetabelianKernelEquiv k κ X₂ f₂ xi₂ p
      let eΔ := (E₁.trans
        (kernelContinuousMulEquiv Φ r₁.toMonoidHom r₂.toMonoidHom hΦ)).trans E₂.symm
      let α := metabelianInducedAbelianEquiv eΔ
      ∀ x, α (geometricProPAbelianGaloisAction k κ X₁ f₁ xi₁ p σ x) =
        geometricProPAbelianGaloisAction k κ X₂ f₂ xi₂ p σ (α x) := by
  intro q₁ q₂ r₁ r₂ Φ hΦ E₁ E₂ eΔ α x
  obtain ⟨g, hg⟩ := (arithmetic_exactSequence_of_isSepClosure k κ X₁ f₁ xi₁).2.1 σ
  let γ := arithmeticMetabelianMk (arithmeticProPProjection p q₁).toMonoidHom.ker
    (arithmeticProPMk p q₁.toMonoidHom.ker g)
  have hγ : r₁ γ = σ := hg
  have hγ₂ : r₂ (Φ γ) = σ := (hΦ γ).trans hγ
  let c₁ := geometricProPMetabelianConjugation k κ X₁ f₁ xi₁ p γ
  let c₂ := geometricProPMetabelianConjugation k κ X₂ f₂ xi₂ p (Φ γ)
  have hkernel (z : MaxSolvQuot (Aut (fiber xi₁) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi₁))) 2) :
      (E₂ (eΔ z) : ArithmeticProPMetabelianQuotient p q₂) = Φ (E₁ z).val := by
    exact congrArg Subtype.val (E₂.apply_symm_apply
      ((kernelContinuousMulEquiv Φ r₁.toMonoidHom r₂.toMonoidHom hΦ) (E₁ z)))
  have hconj (z : MaxSolvQuot (Aut (fiber xi₁) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi₁))) 2) :
      eΔ (c₁ z) = c₂ (eΔ z) := by
    apply E₂.injective
    apply Subtype.ext
    calc
      (E₂ (eΔ (c₁ z)) : ArithmeticProPMetabelianQuotient p q₂) = Φ (E₁ (c₁ z)).val :=
        hkernel (c₁ z)
      _ = Φ (γ * (E₁ z).val * γ⁻¹) := congrArg Φ
        (geometricProPMetabelianConjugation_apply k κ X₁ f₁ xi₁ p γ z)
      _ = Φ γ * Φ (E₁ z).val * (Φ γ)⁻¹ := by
        simp only [map_mul, map_inv]
      _ = Φ γ * (E₂ (eΔ z)).val * (Φ γ)⁻¹ :=
        congrArg (fun w : ArithmeticProPMetabelianQuotient p q₂ => Φ γ * w * (Φ γ)⁻¹)
          (hkernel z).symm
      _ = (E₂ (c₂ (eΔ z))).val :=
        (geometricProPMetabelianConjugation_apply k κ X₂ f₂ xi₂ p (Φ γ) (eΔ z)).symm
  obtain ⟨z, rfl⟩ := metabelianAbelianProjection_surjective _ x
  have h₁ := geometricProPAbelianGaloisAction_projection k κ X₁ f₁ xi₁ p γ z
  have h₂ := geometricProPAbelianGaloisAction_projection k κ X₂ f₂ xi₂ p (Φ γ) (eΔ z)
  change geometricProPAbelianGaloisAction k κ X₁ f₁ xi₁ p (r₁ γ)
    (metabelianAbelianProjection _ z) = metabelianAbelianProjection _ (c₁ z) at h₁
  change geometricProPAbelianGaloisAction k κ X₂ f₂ xi₂ p (r₂ (Φ γ))
    (metabelianAbelianProjection _ (eΔ z)) = metabelianAbelianProjection _ (c₂ (eΔ z)) at h₂
  rw [hγ] at h₁
  rw [hγ₂] at h₂
  change metabelianInducedAbelianEquiv eΔ
      (geometricProPAbelianGaloisAction k κ X₁ f₁ xi₁ p σ
        (metabelianAbelianProjection _ z)) =
    geometricProPAbelianGaloisAction k κ X₂ f₂ xi₂ p σ
      (metabelianInducedAbelianEquiv eΔ (metabelianAbelianProjection _ z))
  rw [h₁, metabelianInducedAbelianEquiv_projection, metabelianInducedAbelianEquiv_projection,
    h₂, hconj]

end AnabelianGeometry.GeometricFundamentalGroup
