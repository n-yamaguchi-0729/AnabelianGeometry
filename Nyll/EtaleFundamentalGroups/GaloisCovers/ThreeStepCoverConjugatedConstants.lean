/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverConstants
public import Nyll.GaloisCohomology.Topology.ConjugateGaloisConstantFieldTransport

/-! # Actual arithmetic labels of corresponding constant fields -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian.MixedAbelianProSigma
open scoped Pointwise

namespace AlgebraicGeometry.FiniteEtale

universe u v w

private theorem range_eq_of_surjective_factorization
    {P : Type u} {G : Type v} {Γ : Type w} [Group P] [Group G] [Group Γ]
    (p₀ : P →* Γ) (u : G →* Γ) (h : P → G) (hs : Function.Surjective h)
    (hEq : ∀ z, p₀ z = u (h z)) :
    p₀.range = u.range := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨h w, (hEq w).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨v, hEq v⟩

/-- The two arithmetic projections on corresponding covering subgroups
determine compatible full constant fields and absolute Galois groups.
The embeddings are compared with the conjugators of the actual
pointed field-extension squares. -/
theorem exists_constantComparisons_of_threeStep_cover_inclusions
    (k E₁ E₂ K : Type) [Field k] [Field E₁] [Field E₂] [Field K]
    [Algebra k E₁] [Algebra k E₂] [Algebra E₁ K] [Algebra E₂ K] [Algebra k K]
    [IsScalarTower k E₁ K] [IsScalarTower k E₂ K] [IsGalois k K]
    [IsSepClosure k K] [IsSepClosure E₁ K] [IsSepClosure E₂ K]
    [FiniteDimensional k E₁] [FiniteDimensional k E₂] [IsAlgClosure E₁ K] [IsAlgClosure E₂ K]
    {S T A B : Scheme}
    (f : S ⟶ Spec (.of k)) (g : T ⟶ Spec (.of k))
    (c : A ⟶ Spec (.of E₁)) (d : B ⟶ Spec (.of E₂))
    [GeometricallyConnected c] [GeometricallyConnected d]
    (a : A ⟶ S) (b : B ⟶ T)
    (ha : a ≫ f = c ≫ Spec.algebraMap k E₁) (hb : b ≫ g = d ≫ Spec.algebraMap k E₂)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ A) (y : Spec (.of Λ) ⟶ B) :
    let p := arithmeticFundamentalGroupHom k K f (x ≫ a)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ b)
    let pA := arithmeticFundamentalGroupHom E₁ K c x
    let qB := arithmeticFundamentalGroupHom E₂ K d y
    ∀ (Φ : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
      (_hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p.ker))
      (e₁ : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage p H)
      (e₂ : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage q (transportThreeStepCover p q Φ H)),
      (∀ z, (e₁ z : π₁ᵉᵗ(x ≫ a)) = fundamentalGroupHom a x z) →
      (∀ z, (e₂ z : π₁ᵉᵗ(y ≫ b)) = fundamentalGroupHom b y z) →
      ∃ (α β : Gal(K/k)) (θ : E₁ ≃ₐ[k] E₂) (D : Gal(K/E₁) ≃ₜ* Gal(K/E₂)),
        (∀ z, (pA z).restrictScalars k = α * p (e₁ z).val * α⁻¹) ∧
        (∀ z, (qB z).restrictScalars k = β * q (e₂ z).val * β⁻¹) ∧
        (∀ z, algebraMap E₂ K (θ z) = (β * α⁻¹) (algebraMap E₁ K z)) ∧
        ∀ z, (D z).restrictScalars k = (β * α⁻¹) * z.restrictScalars k * (β * α⁻¹)⁻¹ := by
  intro p q pA qB Φ hΦ H e₁ e₂ he₁ he₂
  obtain ⟨α, hα⟩ := arithmeticFundamentalGroupHom_fieldExtension_conjugate k E₁ K f c a ha x
  obtain ⟨β, hβ⟩ := arithmeticFundamentalGroupHom_fieldExtension_conjugate k E₂ K g d b hb y
  let H₂ := transportThreeStepCover p q Φ H
  let r₁ : Gal(K/E₁) →* Gal(K/k) :=
    (MulAut.conj α⁻¹).toMonoidHom.comp (AlgEquiv.restrictScalarsHom k)
  let r₂ : Gal(K/E₂) →* Gal(K/k) :=
    (MulAut.conj β⁻¹).toMonoidHom.comp (AlgEquiv.restrictScalarsHom k)
  have hRange₁ : (threeStepCoverOriginalProjection p H).toMonoidHom.range = r₁.range :=
    range_eq_of_surjective_factorization (threeStepCoverOriginalProjection p H).toMonoidHom
      r₁ (pA ∘ e₁.symm)
      ((arithmeticFundamentalGroupHom_surjective E₁ K c x).comp
      e₁.symm.surjective) fun z => by
        change p z.val = α⁻¹ * (pA (e₁.symm z)).restrictScalars k * α
        rw [show _ = _ from hα _, ← he₁, e₁.apply_symm_apply]
        group
        rfl
  have hRange₂ : (threeStepCoverOriginalProjection q H₂).toMonoidHom.range = r₂.range :=
    range_eq_of_surjective_factorization (threeStepCoverOriginalProjection q H₂).toMonoidHom
      r₂ (qB ∘ e₂.symm)
      ((arithmeticFundamentalGroupHom_surjective E₂ K d y).comp
      e₂.symm.surjective) fun z => by
        change q z.val = β⁻¹ * (qB (e₂.symm z)).restrictScalars k * β
        rw [show _ = _ from hβ _, ← he₂, e₂.apply_symm_apply]
        group
        rfl
  have hRange : r₁.range = r₂.range :=
    hRange₁.symm.trans ((threeStepCoverOriginalProjection_range_eq p q Φ hΦ H).trans hRange₂)
  have hConj :
      (MulAut.conj (β * α⁻¹)) • (AlgEquiv.restrictScalarsHom k :
        Gal(K/E₁) →* Gal(K/k)).range =
      (AlgEquiv.restrictScalarsHom k : Gal(K/E₂) →* Gal(K/k)).range := by
    change Subgroup.map _ (AlgEquiv.restrictScalarsHom k :
      Gal(K/E₁) →* Gal(K/k)).range = _
    have hMap := congrArg (Subgroup.map (MulAut.conj β).toMonoidHom) hRange
    rw [MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.map_map, Subgroup.map_map] at hMap
    have h₁ : (MulAut.conj β).toMonoidHom.comp (MulAut.conj α⁻¹).toMonoidHom =
        (MulAut.conj (β * α⁻¹)).toMonoidHom := by
      ext z
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev]
      group
    have h₂ : (MulAut.conj β).toMonoidHom.comp (MulAut.conj β⁻¹).toMonoidHom =
        MonoidHom.id _ := by
      ext z
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, MonoidHom.id_apply]
      group
    rw [h₁, h₂, Subgroup.map_id] at hMap
    exact hMap
  obtain ⟨θ, D, hθ, hD⟩ :=
    GaloisCohomology.exists_constantField_and_galoisEquiv_of_conjugate_ranges
      k E₁ E₂ K (β * α⁻¹) hConj
  exact ⟨α, β, θ, D, fun z => (hα z).trans (by rw [he₁]),
    fun z => (hβ z).trans (by rw [he₂]), hθ, hD⟩

end AlgebraicGeometry.FiniteEtale
