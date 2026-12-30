/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverConstants
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NormalCoverConstantRange

/-! # Constants of corresponding normal three-step covers -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

private theorem range_eq_of_equiv_subgroup
    {G P : Type*} [Group G] [Group P] (i : G →* P) (H : Subgroup P) (e : G ≃* H)
    (he : ∀ z, (e z : P) = i z) : i.range = H := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact he g ▸ (e g).property
  · intro hz
    let h : H := ⟨z, hz⟩
    exact ⟨e.symm h, (he (e.symm h)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply h))⟩

/-- Normal covers matched in the original three-step quotient have canonically
identified constant fields, preserving their embeddings in the common
separable closure. The normality of their arithmetic images removes the
conjugation caused by their original pointed projections. -/
theorem exists_unique_fullConstantAlgEquiv_of_normal_threeStep_cover_inclusions
    (k E₁ E₂ K : Type) [Field k] [Field E₁] [Field E₂] [Field K]
    [Algebra k E₁] [Algebra k E₂] [Algebra E₁ K] [Algebra E₂ K] [Algebra k K]
    [IsScalarTower k E₁ K] [IsScalarTower k E₂ K] [IsGalois k K]
    [IsSepClosure k K] [IsSepClosure E₁ K] [IsSepClosure E₂ K]
    {S T A B : Scheme}
    (f : S ⟶ Spec (.of k)) (g : T ⟶ Spec (.of k))
    [GeometricallyConnected f] [GeometricallyConnected g]
    (c : A ⟶ Spec (.of E₁)) (d : B ⟶ Spec (.of E₂))
    [GeometricallyConnected c] [GeometricallyConnected d]
    (a : A ⟶ S) (b : B ⟶ T)
    (ha : a ≫ f = c ≫ Spec.algebraMap k E₁) (hb : b ≫ g = d ≫ Spec.algebraMap k E₂)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ A) (y : Spec (.of Λ) ⟶ B) :
    let p := arithmeticFundamentalGroupHom k K f (x ≫ a)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ b)
    ∀ (Φ : ArithmeticThreeStepQuotient p.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient q.toMonoidHom.ker)
      (_hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p.toMonoidHom.ker)) [H.toSubgroup.Normal]
      (e₁ : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage p H)
      (e₂ : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage q (transportThreeStepCover p q Φ H)),
      (∀ z, (e₁ z : π₁ᵉᵗ(x ≫ a)) = fundamentalGroupHom a x z) →
      (∀ z, (e₂ z : π₁ᵉᵗ(y ≫ b)) = fundamentalGroupHom b y z) →
      ∃! θ : E₁ ≃ₐ[k] E₂, ∀ z, algebraMap E₂ K (θ z) = algebraMap E₁ K z := by
  intro p q Φ hΦ H hNormal e₁ e₂ he₁ he₂
  let H₂ := transportThreeStepCover p q Φ H
  let u := (fundamentalGroupHom a x).toMonoidHom
  let v := (fundamentalGroupHom b y).toMonoidHom
  have hU : u.range = (threeStepCoverPreimage p H).toSubgroup :=
    range_eq_of_equiv_subgroup u _ e₁.toMulEquiv he₁
  have hV : v.range = (threeStepCoverPreimage q H₂).toSubgroup :=
    range_eq_of_equiv_subgroup v _ e₂.toMulEquiv he₂
  have hNormal₁ : u.range.Normal := by
    rw [hU]
    exact hNormal.comap (arithmeticThreeStepMk p.toMonoidHom.ker).toMonoidHom
  have hNormalH₂ : H₂.toSubgroup.Normal := hNormal.comap Φ.symm.toMulEquiv.toMonoidHom
  have hNormal₂ : v.range.Normal := by
    rw [hV]
    exact hNormalH₂.comap (arithmeticThreeStepMk q.toMonoidHom.ker).toMonoidHom
  have hRange₁ := arithmeticCoverProjection_range_of_normal k E₁ K f c a ha x hNormal₁
  have hRange₂ := arithmeticCoverProjection_range_of_normal k E₂ K g d b hb y hNormal₂
  have hSame : (p.toMonoidHom.comp u).range = (q.toMonoidHom.comp v).range := by
    have h₁ : (p.toMonoidHom.comp u).range =
        (threeStepCoverOriginalProjection p H).toMonoidHom.range := by
      change (p.toMonoidHom.comp u).range =
        (p.toMonoidHom.comp (threeStepCoverPreimage p H).toSubgroup.subtype).range
      rw [MonoidHom.range_comp, MonoidHom.range_comp, hU, Subgroup.range_subtype]
    have h₂ : (q.toMonoidHom.comp v).range =
        (threeStepCoverOriginalProjection q H₂).toMonoidHom.range := by
      change (q.toMonoidHom.comp v).range =
        (q.toMonoidHom.comp (threeStepCoverPreimage q H₂).toSubgroup.subtype).range
      rw [MonoidHom.range_comp, MonoidHom.range_comp, hV, Subgroup.range_subtype]
    exact h₁.trans ((threeStepCoverOriginalProjection_range_eq p q Φ hΦ H).trans h₂.symm)
  exact GaloisCohomology.exists_unique_algEquiv_of_galoisRestrictScalars_range_eq k E₁ K E₂
    (hRange₁.symm.trans (hSame.trans hRange₂))

end AlgebraicGeometry.FiniteEtale
