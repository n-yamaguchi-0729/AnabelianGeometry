/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotientTransitivity

/-! # The full geometric abelianization under prime-set reduction -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X₁ X₂ : Scheme.{u}}
  [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f₁ : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) f₂ : Scheme)]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ pullback (Spec.algebraMap k κ) f₁)
  (x₂ : Spec (.of Ω₂) ⟶ pullback (Spec.algebraMap k κ) f₂)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁
  (x₁ ≫ pullback.snd (Spec.algebraMap k κ) f₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂
  (x₂ ≫ pullback.snd (Spec.algebraMap k κ) f₂)

/-- Decreasing the primes in the second geometric step of a marked isomorphism
retains its action on the full abelianizations of the actual geometric fibres. -/
theorem exists_geometricAbelianEquivOfMixed_eq_of_subset
    {sigma tau : Set ℕ} (h : tau ⊆ sigma) :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (E : ArithmeticQuotient sigma p₁.ker ≃ₜ* ArithmeticQuotient sigma p₂.ker)
      (hE : ∀ z, arithmeticProjection sigma p₂ (E z) = arithmeticProjection sigma p₁ z),
    ∃ (e : ArithmeticQuotient tau p₁.ker ≃ₜ* ArithmeticQuotient tau p₂.ker)
      (he : ∀ z, arithmeticProjection tau p₂ (e z) = arithmeticProjection tau p₁ z),
      (∀ z, e (arithmeticChangeSigma h p₁ z) = arithmeticChangeSigma h p₂ (E z)) ∧
      geometricAbelianEquivOfMixed k κ f₁ f₂ x₁ x₂ tau e he =
        geometricAbelianEquivOfMixed k κ f₁ f₂ x₁ x₂ sigma E hE := by
  intro p₁ p₂ E hE
  obtain ⟨e, he, hsq, hfirst⟩ := exists_arithmeticMixedEquiv_of_subset p₁ p₂ h E hE
  refine ⟨e, he, hsq, ?_⟩
  apply ContinuousMulEquiv.ext
  intro a
  apply (geometricFirstKernelEquiv k κ X₂ f₂ x₂).injective
  apply Subtype.ext
  rw [geometricAbelianEquivOfMixed_first k κ f₁ f₂ x₁ x₂ tau e he a,
    geometricAbelianEquivOfMixed_first k κ f₁ f₂ x₁ x₂ sigma E hE a, hfirst]

end AnabelianGeometry.ArithmeticIsomorphisms
