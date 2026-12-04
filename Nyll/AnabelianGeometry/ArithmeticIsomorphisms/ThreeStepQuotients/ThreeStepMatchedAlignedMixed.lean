/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.NormalCoverInclusionAfterPath

/-! # The mixed comparison on matched normal covers over their common constants -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact threeStepKernelCompact

/-- Once the literal covering inclusions are compared at the same arithmetic
points over the common constants, the original three-step map prescribes the
mixed comparison over exactly that constant field. -/
theorem exists_mixed_of_threeStep_of_alignedNormalCover
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K]
    {X₁ X₂ : Scheme} [ConnectedSpace X₁] [ConnectedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    (A₁ : FiniteEtale X₁) (A₂ : FiniteEtale X₂) [IsConnected A₁] [IsConnected A₂]
    (g₁ : A₁.left ⟶ Spec (.of E)) (g₂ : A₂.left ⟶ Spec (.of E))
    {Ω₁ Ω₂ Λ₁ Λ₂ : Type} [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
    (y₁ : Spec (.of Λ₁) ⟶ A₁.left) (y₂ : Spec (.of Λ₂) ⟶ A₂.left)
    (s₁ : fiber (y₁ ≫ A₁.hom) ≅ fiber x₁) (s₂ : fiber (y₂ ≫ A₂.hom) ≅ fiber x₂)
    (w₁ : (fiber x₁).obj A₁) (w₂ : (fiber x₂).obj A₂) (sigma : Set ℕ) :
    let p := arithmeticFundamentalGroupHom k K f₁ x₁
    let q := arithmeticFundamentalGroupHom k K f₂ x₂
    let pA := arithmeticFundamentalGroupHom E K g₁ y₁
    let qA := arithmeticFundamentalGroupHom E K g₂ y₂
    let i₁ := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s₁)).comp
      (fundamentalGroupHom A₁.hom y₁)
    let i₂ := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s₂)).comp
      (fundamentalGroupHom A₂.hom y₂)
    (∀ z, p (i₁ z) = (pA z).restrictScalars k) →
    (∀ z, q (i₂ z) = (qA z).restrictScalars k) →
    ∀ (Φ : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
      (_hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p.ker)) [H.toSubgroup.Normal],
    arithmeticFirstKernel (arithmeticThreeStepProjection p).ker ≤ H.toSubgroup →
    MulAction.stabilizer π₁ᵉᵗ(x₁) w₁ = (threeStepCoverPreimage p H).toSubgroup →
    MulAction.stabilizer π₁ᵉᵗ(x₂) w₂ =
      (threeStepCoverPreimage q (transportThreeStepCover p q Φ H)).toSubgroup →
    ∃ Ψ : ArithmeticQuotient sigma pA.ker ≃ₜ* ArithmeticQuotient sigma qA.ker,
      (∀ z, arithmeticProjection sigma qA (Ψ z) = arithmeticProjection sigma pA z) ∧
      (∀ u : π₁ᵉᵗ(y₁), ∀ v : π₁ᵉᵗ(y₂),
        arithmeticThreeStepMk q.ker (i₂ v) = Φ (arithmeticThreeStepMk p.ker (i₁ u)) →
        Ψ (arithmeticMk sigma pA.ker u) = arithmeticMk sigma qA.ker v) ∧
      ∀ u : π₁ᵉᵗ(y₁), ∃ v : π₁ᵉᵗ(y₂),
        arithmeticThreeStepMk q.ker (i₂ v) = Φ (arithmeticThreeStepMk p.ker (i₁ u)) := by
  intro p q pA qA i₁ i₂ hp hq Φ hΦ H hNormal hFirst hw₁ hw₂
  let H₂ := transportThreeStepCover p q Φ H
  let : H₂.toSubgroup.Normal := transportThreeStepCover_normal p q Φ H
  let N₁ := (threeStepCoverPreimage p H).toSubgroup
  let N₂ := (threeStepCoverPreimage q H₂).toSubgroup
  let : N₁.Normal := threeStepCoverPreimage_normal p H
  let : N₂.Normal := threeStepCoverPreimage_normal q H₂
  obtain ⟨e₁, he₁⟩ := exists_normalCoverGroupEquiv_of_fiberIso x₁ A₁ w₁ N₁ hw₁ y₁ s₁
  obtain ⟨e₂, he₂⟩ := exists_normalCoverGroupEquiv_of_fiberIso x₂ A₂ w₂ N₂ hw₂ y₂ s₂
  let r : Gal(K/E) →* Gal(K/k) := AlgEquiv.restrictScalarsHom k
  have hr : Function.Injective r := AlgEquiv.restrictScalars_injective k
  have hp₁ (z : π₁ᵉᵗ(y₁)) : threeStepCoverOriginalProjection p H (e₁ z) = r (pA z) := by
    change p (e₁ z).val = _
    rw [he₁ z]
    exact hp z
  have hq₂ (z : π₁ᵉᵗ(y₂)) : threeStepCoverOriginalProjection q H₂ (e₂ z) = r (qA z) := by
    change q (e₂ z).val = _
    rw [he₂ z]
    exact hq z
  obtain ⟨Ψ, hΨ, hRep⟩ := exists_threeStepCoverMixedTransport_of_restricted_markings
    p q Φ hΦ H hFirst sigma pA qA r hr e₁ e₂ hp₁ hq₂
  refine ⟨Ψ, hΨ, ?_, ?_⟩
  · intro u v hMatch
    apply hRep u v
    rw [he₁ u, he₂ v]
    exact hMatch
  · intro u
    let z := threeStepCoverMap p H (e₁ u)
    obtain ⟨v, hv⟩ :=
      threeStepCoverMap_surjective q H₂ (threeStepCoverQuotientEquiv p q Φ H z)
    refine ⟨e₂.symm v, ?_⟩
    change arithmeticThreeStepMk q.ker
        (continuousConjAut s₂ (fundamentalGroupHom A₂.hom y₂ (e₂.symm v))) =
      Φ (arithmeticThreeStepMk p.ker (continuousConjAut s₁ (fundamentalGroupHom A₁.hom y₁ u)))
    rw [← he₁ u, ← he₂ (e₂.symm v), e₂.apply_symm_apply]
    exact congrArg Subtype.val hv

end AnabelianGeometry.ArithmeticIsomorphisms
