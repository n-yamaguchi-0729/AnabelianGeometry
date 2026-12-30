/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedMixedWildKernel
public import Nyll.ProCGroups.Abelian.ArithmeticMixedEquivDescent
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap

/-! # A marked mixed isomorphism descends to the tame mixed quotients -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

universe u v

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (hpq : (p : ℕ) ≠ ringChar k) (hsigma : ringChar k ∉ sigma)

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

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) x)
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include he hpSigma hpq hsigma hhyperbolic₁ hhyperbolic₂ in
/-- The two original tame quotients inherit a marked mixed isomorphism
induced by the specified étale equivalence. The first geometric abelian
layer retains every prime, including the characteristic. -/
theorem exists_markedTameMixedEquiv_of_markedEtaleMixed :
    ∃ E : ArithmeticQuotient sigma (ρ₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (ρ₂).toMonoidHom.ker,
      (∀ z, E (arithmeticMap sigma π₁ ρ₁ s₁ (ContinuousMonoidHom.id Gal(κ/k)) b₁ z) =
        arithmeticMap sigma π₂ ρ₂ s₂ (ContinuousMonoidHom.id Gal(κ/k)) b₂ (e z)) ∧
      ∀ z, arithmeticProjection sigma ρ₂ (E z) = arithmeticProjection sigma ρ₁ z := by
  have he' (z) : arithmeticProjection sigma π₁ (e.symm z) =
      arithmeticProjection sigma π₂ z :=
    (he (e.symm z)).symm.trans (congrArg (arithmeticProjection sigma π₂) (e.apply_symm_apply z))
  have h := markedMixedMap_tameProjection_ker_le
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma hpq hsigma e he hhyperbolic₁ hhyperbolic₂
  have h' := markedMixedMap_tameProjection_ker_le
    k κ c₂ c₁ j₂ j₁ sigma p hpSigma hpq hsigma e.symm he' hhyperbolic₂ hhyperbolic₁
  exact exists_arithmeticMap_equiv_of_ker_le sigma π₁ π₂ ρ₁ ρ₂ s₁ s₂
    (tameProjection_surjective c₁ j₁ η₁) (tameProjection_surjective c₂ j₂ η₂)
    b₁ b₂ e he (fun _ hx => h hx) (fun _ hx => h' hx)

end AnabelianGeometry.FiniteField
