/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.GenericEtaleTameMixedReduction
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstSquare
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotientTransitivity

/-! # Étale to tame comparison retaining the full first action -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "ρ₁" => tameArithmeticProjection k κ c₁ j₁ η₁
local notation "ρ₂" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "s₁" => tameProjection c₁ j₁ η₁
local notation "s₂" => tameProjection c₂ j₂ η₂
local notation "b₁" => tameArithmeticProjection_apply_projection k κ c₁ j₁ η₁
local notation "b₂" => tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂

local notation "g₁" => SmoothProperCurve.geometricGenus k c₁
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c₁ j₁)

/-- Restrict the derived primes of an arbitrary marked étale mixed isomorphism
and descend to tame groups. The resulting map on the full first quotients
commutes with both original tame projections and the given first equivalence. -/
theorem exists_genericTameMixedEquiv_first_of_subset
    {sigma tau : Set ℕ} (hsub : tau ⊆ sigma) (hp : ringChar k ∉ tau)
    (hPrime : ∃ ℓ ∈ tau, ℓ.Prime) (hHyper : 2 < 2 * g₁ + r₁)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    ∃ (E : ArithmeticQuotient tau (ρ₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient tau (ρ₂).toMonoidHom.ker)
      (hE : ∀ z, arithmeticProjection tau ρ₂ (E z) = arithmeticProjection tau ρ₁ z),
      (∀ z, E (arithmeticMap tau π₁ ρ₁ s₁ (ContinuousMonoidHom.id Gal(κ/k)) b₁
          (arithmeticChangeSigma hsub π₁ z)) =
        arithmeticMap tau π₂ ρ₂ s₂ (ContinuousMonoidHom.id Gal(κ/k)) b₂
          (arithmeticChangeSigma hsub π₂ (e z))) ∧
      ∀ x, firstEquivOfMarked tau ρ₁ ρ₂ E hE (firstMapOverBase π₁ ρ₁ s₁ b₁ x) =
        firstMapOverBase π₂ ρ₂ s₂ b₂ (firstEquivOfMarked sigma π₁ π₂ e he x) := by
  obtain ⟨a, ha, hchange, hfirst⟩ := exists_arithmeticMixedEquiv_of_subset π₁ π₂ hsub e he
  obtain ⟨E, hcomm, hE⟩ := exists_genericTameMixedEquiv_of_hyperbolic
    k κ c₁ c₂ j₁ j₂ tau hp hPrime hHyper a ha
  refine ⟨E, hE, ?_, ?_⟩
  · intro z
    rw [hcomm, hchange]
  · intro x
    rw [← hfirst]
    exact firstEquivOfMarked_commutes_arithmeticMap
      tau π₁ π₂ ρ₁ ρ₂ s₁ s₂ b₁ b₂ a ha E hE hcomm x

end AnabelianGeometry.FiniteField
