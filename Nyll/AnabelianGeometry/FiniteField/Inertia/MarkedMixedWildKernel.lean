/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedFirstWildKernel
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildProSigmaImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.FirstCoverWildTest
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.FirstProjectionProSigma

/-! # Vanishing of the wild kernel in the opposite tame mixed quotient -/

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
local notation "ρ₂" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "s₁" => tameProjection c₁ j₁ η₁
local notation "s₂" => tameProjection c₂ j₂ η₂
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
/-- Once boundary inertia has been recognized in the full first quotient,
its remaining wild image is contained in a pro-Σ subgroup and vanishes.
Only the derived prime set excludes the characteristic. -/
theorem markedMixedMap_tameProjection_ker_le :
    (s₁).toMonoidHom.ker ≤
      (markedMixedMap sigma π₁ π₂ ρ₂ s₂ b₂ e).toMonoidHom.ker := by
  let q := firstMapOverBase π₂ ρ₂ s₂ b₂
  have hq : (s₂).toMonoidHom.ker ≤ (firstQuotientPullback π₂ q).toMonoidHom.ker := by
    intro x hx
    have hx' : s₂ x = 1 := hx
    exact (firstMapOverBase_apply_mk π₂ ρ₂ s₂ b₂ x).trans
      ((congrArg (arithmeticFirstMk (ρ₂).toMonoidHom.ker) hx').trans (map_one _))
  have h := firstEquivOfMarked_tameProjection_ker_le
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma hpq e he hhyperbolic₁ hhyperbolic₂ q hq
  let D := (firstProjection (ρ₂).toMonoidHom.ker sigma).toMonoidHom.ker
  let T := markedMixedMap sigma π₁ π₂ ρ₂ s₂ b₂ e
  have hD : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) D :=
    firstProjection_ker_hasOpenNormalBasisInClass (ρ₂).toMonoidHom.ker sigma
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  apply tameProjection_ker_le_of_proSigma_image c₁ j₁ (ringChar k) hsigma D hD η₁ T
  intro x hx
  exact (firstProjection_markedMixedMap sigma π₁ π₂ ρ₂ s₂ b₂ e he x).trans (h hx)

end AnabelianGeometry.FiniteField
