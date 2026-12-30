/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Full étale first realization of a marked mixed isomorphism at given base points -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {C₁ C₂ U₁ U₂ : Scheme} (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x₁ : Spec (.of Ω) ⟶ U₁) (x₂ : Spec (.of Λ) ⟶ U₂)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂

/-- A semilinear isomorphism of the open pairs inducing the original marked
first action. On the whole geometric kernel, including the wild part, the
actions agree exactly. On the arithmetic first quotient a single element of
the target geometric kernel conjugates the two actions. -/
@[expose] def EtaleMixedFirstRealization
    (sigma : Set ℕ)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) : Prop :=
  ∃ (τ : k ≃+* k) (v : C₁ ≅ C₂) (u : U₁ ≅ U₂),
    (u.hom ≫ j₂ = j₁ ≫ v.hom) ∧
    (v.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
    (u.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = j₁ ≫ c₁) ∧
    ∃ s : fiber (x₁ ≫ u.hom) ≅ fiber x₂,
      let E := firstEquivOfMarked sigma π₁ π₂ e he
      let T := fun g => continuousConjAut s (fundamentalGroupHom u.hom x₁ g)
      (∀ g : (π₁).toMonoidHom.ker, arithmeticFirstMk (π₂).toMonoidHom.ker (T g.val) =
        E (arithmeticFirstMk (π₁).toMonoidHom.ker g.val)) ∧
      ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
        ∀ g : π₁ᵉᵗ(x₁), arithmeticFirstMk (π₂).toMonoidHom.ker (T g) =
          b.val⁻¹ * E (arithmeticFirstMk (π₁).toMonoidHom.ker g) * b.val

end AnabelianGeometry.FiniteField
