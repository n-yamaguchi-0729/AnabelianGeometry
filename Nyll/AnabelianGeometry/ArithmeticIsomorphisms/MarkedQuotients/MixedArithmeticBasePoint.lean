module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint

/-!
# Original mixed maps at arbitrary arithmetic base points

Arithmetic-preserving comparisons of the actual fibre functors transport the given mixed map
to the projections of any specified geometric points. The proved first-quotient construction
then gives an equivariant isomorphism of the actual geometric abelianizations. No full
arithmetic-group lift is used.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

private theorem kernel_map_equiv_of_comm
    {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Q]
    (p : P →* Γ) (q : Q →* Γ) (e : P ≃ₜ* Q) (he : ∀ x, q (e x) = p x) :
    p.ker.map e.toMonoidHom = q.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).trans hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (he (e.symm y)).symm.trans
      ((congrArg q (e.apply_symm_apply y)).trans hy)

section

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X₁ X₂ : Scheme.{u}}
  [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyConnected f₂]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f₁ : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f₂ : Scheme)]
  {Ω₁ Ω₂ Λ₁ Λ₂ : Type u}
  [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂]
  [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
  (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
  (y₁ : Spec (.of Λ₁) ⟶ pullback (Spec.algebraMap k κ) f₁)
  (y₂ : Spec (.of Λ₂) ⟶ pullback (Spec.algebraMap k κ) f₂)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ x₂
local notation "z₁" => y₁ ≫ pullback.snd (Spec.algebraMap k κ) f₁
local notation "z₂" => y₂ ≫ pullback.snd (Spec.algebraMap k κ) f₂
local notation "ρ₁" => arithmeticFundamentalGroupHom k κ f₁ z₁
local notation "ρ₂" => arithmeticFundamentalGroupHom k κ f₂ z₂

/-- The original mixed isomorphism, at arbitrary arithmetic geometric points,
supplies Galois-equivariant actual geometric abelianizations at the specified
geometric points. Arithmetic fibre comparisons are constructed internally. -/
theorem exists_geometricAbelianEquiv_equivariant_of_markedMixed :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (_he : ∀ γ, arithmeticProjection sigma p₂ (e γ) = arithmeticProjection sigma p₁ γ),
      ∃ A : TopologicalAbelianization π₁ᵉᵗ(y₁) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(y₂),
        ∀ (σ : κ ≃ₐ[k] κ) v,
          A (geometricAbelianGaloisAction k κ X₁ f₁ y₁ σ v) =
            geometricAbelianGaloisAction k κ X₂ f₂ y₂ σ (A v) := by
  intro p₁ p₂ e he
  let q₁ := ρ₁
  let q₂ := ρ₂
  obtain ⟨t₁, ht₁⟩ := exists_arithmetic_preserving_fiberIso k κ f₁ x₁ z₁
  obtain ⟨t₂, ht₂⟩ := exists_arithmetic_preserving_fiberIso k κ f₂ x₂ z₂
  let T₁ := CategoryTheory.PreGaloisCategory.continuousConjAut t₁
  let T₂ := CategoryTheory.PreGaloisCategory.continuousConjAut t₂
  have hK₁ : p₁.toMonoidHom.ker.map T₁.toMonoidHom = q₁.toMonoidHom.ker :=
    kernel_map_equiv_of_comm p₁.toMonoidHom q₁.toMonoidHom T₁ ht₁
  have hK₂ : p₂.toMonoidHom.ker.map T₂.toMonoidHom = q₂.toMonoidHom.ker :=
    kernel_map_equiv_of_comm p₂.toMonoidHom q₂.toMonoidHom T₂ ht₂
  let B₁ := arithmeticCongr sigma p₁.toMonoidHom.ker q₁.toMonoidHom.ker T₁ hK₁
  let B₂ := arithmeticCongr sigma p₂.toMonoidHom.ker q₂.toMonoidHom.ker T₂ hK₂
  have hB₁ := arithmeticCongr_over_base sigma p₁ q₁ T₁ hK₁ ht₁
  have hB₂ := arithmeticCongr_over_base sigma p₂ q₂ T₂ hK₂ ht₂
  let E := ContinuousMulEquiv.transportAcrossEquivs B₁.symm B₂.symm e
  have hE : ∀ γ, arithmeticProjection sigma q₂ (E γ) =
      arithmeticProjection sigma q₁ γ := by
    intro γ
    change arithmeticProjection sigma q₂ (B₂ (e (B₁.symm γ))) = _
    rw [hB₂, he, ← hB₁, B₁.apply_symm_apply]
  exact ⟨geometricAbelianEquivOfMixed k κ f₁ f₂ y₁ y₂ sigma E hE,
    geometricAbelianEquivOfMixed_equivariant k κ f₁ f₂ y₁ y₂ sigma E hE⟩

end

end AnabelianGeometry.ArithmeticIsomorphisms
